"""Offline Lean 4.33.1 replay in a new directory, no Lake or project side effects."""
from pathlib import Path
import sys,os,shutil,hashlib,subprocess

HERE=Path(__file__).resolve().parent
pins={'Audit.lean':'fea7563391e8b4629379dc617ee879f86c35a8af757ec0cd432a9f198b206774',
      'Region.lean':'43bba0185500ccafe321402b44c2b2f298b5509d1aac20e62a7ae7b5e3851a27',
      'Statement.lean':'8edf0cfa1e41b5a86d371f9faa8b37aeace720e7d4a20ed199f1f9d4227b09ec',
      'expected.txt':'4c280b94220bd3ffc4aa9c6ce9f7fcb959355405cd1244aa13bba49d5401faea'}

pins.update({
    'RowStatement.lean':'1b3788a553fdc94184ac0e06c79e9717814dd518bd1a33a44dbb947482f6b7f9',
    'Rows.lean':'badae0e47c13513b5e683e2bed044a73304f3f70a134868b79070b801d45219f',
    'RowControls.lean':'b69ca83066908aedf2a271ecf18930199674a7f63558d8174500cb7d4f1fde5f',
    'RowAudit.lean':'bdcf2fcf7312f1395783d7f0eed12cf6f589e68641f776e57df0484ce1794f2a',
    'row-expected.txt':'e9320f383735578a74e1111985b8631153489311f4f4d01c08d997cc900db9fe',
})

pins.update({
    'Design.lean':'29c91c796e0d98e55f57752524ed526376d5cb8b13d350619c49c024096be71a',
    'Totals.lean':'6124e67fa2edbf75dcc4e3939e1f239d23fb00e0de6aaa57fc34e856c2405154',
    'Envelope.lean':'cdc6c5d2f67fa44697a1473169339337cb1ac902570ec21fb7dde09d1b8df8c0',
    'Pooling.lean':'ff01d959b867f9e767d288e1f0b8f8a4263ab1f0d2be59df3de7f70dafc9cc38',
    'Separation.lean':'86d2de83c62a95fcbbb288daa368091c641b7772121608e0561c9470f3b7596c',
    'Prices.lean':'f64a2105adb1f7bec6c32bebc121fa23f49abe357bdcfbd760c63a9b2092dd1e',
    'Within.lean':'9537faf722d1e87112390abeb02a3ca65d0254dc4504432731e29d269d16dff8',
    'Across.lean':'6bc2cd7d8a9bf5237b856276a2e93b31f256d4b2572e8ef89a82f012699562fc',
    'Allocation.lean':'6efc7ed24abdc27fe03974815ff6075411456415ba383fd4b2873bb1a6dab722',
    'Examples.lean':'34c6b0611ece5303a05b3b400fc4ce3b2f9074ebeec9980c7b3a72a75ac5dcfc',
    'AllocationAudit.lean':'972c2d3280610d8ca847b547fe19fd28e4361ce22997e8db317724530b33c6b8',
    'allocation-expected.txt':'db1a51f8beed6161d473d13b22ad08cb43d4832f4f407ae5300e8928c82576cd',
})

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def exact(code,text,ref):return code==0 and text==ref
def main(sdk,folder):
    if not __debug__:raise RuntimeError('Do not disable assertions')
    assert all(sha(HERE/f)==d for f,d in pins.items())
    folder.mkdir(mode=0o700)
    env={k:v for k,v in os.environ.items()if not k.startswith('LEAN')}
    env.update(LEAN_PATH=str(folder),PATH=str(sdk/'bin')+os.pathsep+env['PATH'])
    def call(name,*args):
        p=subprocess.run([sdk/'bin'/name,*args],env=env,cwd=folder,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,timeout=90,text=True)
        assert 'PANIC'not in p.stdout
        return p.returncode,p.stdout
    code,ver=call('lean','--version')
    assert not code and 'version 4.33.1,'in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'in ver
    print('Lean 4.33.1, verified commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6')
    ref=(HERE/'expected.txt').read_text()
    second=(HERE/'row-expected.txt').read_text()
    third=(HERE/'allocation-expected.txt').read_text()
    for m in ('Statement','Region','Audit','RowStatement','Rows','RowControls','RowAudit',
              'Design','Totals','Envelope','Pooling','Separation','Prices',
              'Within','Across','Allocation','Examples','AllocationAudit'):
        fn=m+'.lean';out=m+'.olean'
        shutil.copyfile(HERE/fn,folder/fn)
        code,txt=call('lean','-j1','-M1024','-o',out,fn)
        assert exact(code,txt,ref if m=='Audit' else second if m=='RowAudit' else third if m=='AllocationAudit' else ''),txt
        dg=sha(folder/out)
        e,t=call('leanchecker','-v',m)
        assert not e and t.strip()=='replaying '+m and dg==sha(folder/out),(e,t)
        print(t.strip())
    assert 'sorryAx' not in ref
    print(ref,end='')
    for a,b in [('region : Target','region : True → Target'),('Quot.sound','sorryAx'),
                ('achievable M R b e p ↔ parts M R b e p','parts M R b e p ↔ parts M R b e p')]:
        assert not exact(0,ref.replace(a,b),ref)
    assert not exact(1,ref,ref) and not exact(0,ref+'PANIC at',ref)
    neg=folder/'Extra.lean'
    neg.write_text('import Region\nopen RiskRegion\ntheorem padded (_ : True) : Target := region\nexample : Target := padded\n')
    c,t=call('lean','-j1','-M1024',neg.name)
    assert c==1 and t.strip()==('Extra.lean:4:20: error: Type mismatch\n  padded\nhas type\n'
                               '  True → Target\nbut is expected to have type\n  Target'),t
    assert 'sorryAx' not in second
    print(second,end='')
    for x,y in [('compatible : RowTarget','compatible : True → RowTarget'),
                ('Realizable q ↔ Constraints q','Constraints q ↔ Constraints q'),
                ('Quot.sound','sorryAx'),('split_tie','forced_tie')]:
        assert not exact(0,second.replace(x,y),second)
    more=folder/'RowExtra.lean'
    more.write_text('import Rows\nopen Prediction\ntheorem padded (_ : True) : RowTarget := compatible\nexample : RowTarget := padded\n')
    c,t=call('lean','-j1','-M1024',more.name)
    assert c==1 and t.strip()==('RowExtra.lean:4:23: error: Type mismatch\n  padded\nhas type\n'
                               '  True → RowTarget\nbut is expected to have type\n  RowTarget'),t
    assert 'sorryAx' not in third
    print(third,end='')
    for x,y in [('criterion : Criterion','criterion : True → Criterion'),
                ('b + e = c + f','b + e = b + e'),('b ≠ c','b = c'),
                ('across D ∧ along D','across D ∨ along D'),('Quot.sound','sorryAx'),
                ('min 1 (b + e)','b + e'),('saturation :','changed :')]:
        assert x in third and not exact(0,third.replace(x,y),third)
    bad=folder/'Wrong.lean'
    bad.write_text('import Allocation\nopen Summaries\ntheorem extra (_ : True) : Criterion := criterion\nexample : Criterion := @extra\n')
    c,t=call('lean','-j1','-M1024',bad.name)
    assert c==1 and t.strip()==('Wrong.lean:4:23: error: Type mismatch\n  extra\nhas type\n'
                               '  True → Criterion\nbut is expected to have type\n  Criterion'),t
    print('PASS: 18 replays, 4 targets, 6 controls, 16 transcript checks and 3 type rejections')
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
