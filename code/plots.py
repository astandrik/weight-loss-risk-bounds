"""Draw the same three vector figures for the PDF and standalone exports."""
from pathlib import Path
import csv,json,math
from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

INK='#132d3e'; FAINT='#d8e0e5'; GREY='#49616d'; SKY='#eaf4f3'; TEAL='#006b67'; WARM='#b33f26'
WIDTH=492
HEIGHT={'contrast':121,'region':206,'screen':207}

def fonts(folder):
    f={'roman':'STIXGeneral','bold':'STIXGeneralBol','em':'STIXGeneralItalic','emBold':'STIXGeneralBolIta',
       'label':'DejaVuSans','labelB':'DejaVuSans-Bold'}
    for k,v in f.items():
        fm.registerFont(TTFont(k,str(folder/(v+'.ttf'))))
    fm.registerFontFamily('roman',normal='roman',bold='bold',italic='em',boldItalic='emBold')

def line(c,x,y,xe,ye,cl=FAINT,lw=.6):
    c.setLineWidth(lw);c.setStrokeColor(color(cl));c.line(x,y,xe,ye)

def txt(c,x,y,s,size=8,face='label',cl=GREY,f='left'):
    c.setFont(face,size);c.setFillColor(color(cl))
    writer={'left':c.drawString,'middle':c.drawCentredString,'right':c.drawRightString}[f]
    writer(x,y,str(s))

def block(c,x,y,w,h,cl):
    c.setFillColor(color(cl));c.rect(x,y,w,h,fill=1,stroke=0)

def circle(c,x,y,r,fill,stroke=None):
    c.setFillColor(color(fill))
    if stroke:
        c.setStrokeColor(color(stroke));c.setLineWidth(1.35)
    c.circle(x,y,r,stroke=int(bool(stroke)),fill=1)

def contrast(c,source):
    dat=json.loads((source/'polygons.json').read_text())
    def tx(x):return 63+8.95*x
    for j in [0,10,20,30,40]:
        line(c,tx(j),18,tx(j),94)
        txt(c,tx(j),5,j,7.4,f='middle')
    for b,y in enumerate(dat):
        r=dat[y];b0=64-39*b
        block(c,tx(0),b0,tx(100*r['cap'])-tx(0),20,INK)
        block(c,tx(100*r['cap']),b0,tx(100*r['gap'])-tx(100*r['cap']),20,TEAL)
        txt(c,1,b0+6,'C'+y,9.5,'labelB',INK)
        txt(c,(tx(0)+tx(100*r['cap']))/2,b0+6,'%.2f'%(100*r['cap']),8.6,'labelB','#ffffff','middle')
        txt(c,(tx(100*r['cap'])+tx(100*r['gap']))/2,b0+6,'%.2f'%(100*r['extra']),9.2,'labelB','#ffffff','middle')
        txt(c,tx(100*r['gap'])+8,b0+6,'%.2f'%(100*r['gap']),9.1,'labelB',INK)
    block(c,63,105,10,8,INK);txt(c,79,105,'Attainable difference',8.1,cl=INK)
    block(c,211,105,10,8,TEAL);txt(c,227,105,'Minimum shortfall',8.1,cl=INK)
    txt(c,WIDTH,105,'Percentage points',7.8,f='right')

def region(c,source):
    dat=json.loads((source/'polygons.json').read_text())
    for j,y in enumerate(dat):
        r=dat[y]
        x0=49+242*j;y0=29;size=142
        def axis(z):return x0+size*z
        def vert(z):return y0+size*z
        for tick in (0,.25,.5,.75,1):
            line(c,x0,vert(tick),x0+size,vert(tick));line(c,axis(tick),y0,axis(tick),y0+size)
            txt(c,x0-6,vert(tick)-2.3,str(int(tick*100)),7.1,f='right')
            txt(c,axis(tick),y0-11,str(int(tick*100)),7.1,f='middle')
        line(c,x0,y0,x0,y0+size,INK);line(c,x0,y0,x0+size,y0,INK)
        a=c.beginPath()
        for i,(u,v)in enumerate(r['poly']):
            (a.lineTo if i else a.moveTo)(axis(u),vert(v))
        a.close()
        c.setStrokeColor(color(TEAL));c.setFillColor(color('#d5ece8'));c.setLineWidth(.95);c.drawPath(a,stroke=1,fill=1)
        c.setDash(2,2);line(c,x0,y0,x0+size,y0+size,GREY,.6);c.setDash()
        u,v=r['obs'];x,yv=r['fit'];e=r['err']
        c.setLineWidth(.82);c.setStrokeColor(color(WARM))
        c.rect(axis(u-e),vert(v-e),2*size*e,2*size*e,stroke=1,fill=0)
        circle(c,axis(x),vert(yv),2.6,TEAL)
        circle(c,axis(u),vert(v),2.85,WARM)
        txt(c,x0,178,'C'+y,8.5,'labelB',INK)
        txt(c,x0+size,178,'%.2f pp'%(100*e),8.2,'labelB',WARM,'right')
        txt(c,x0+size/2,3,'Control mortality (%)',7.8,f='middle')
        c.saveState();c.translate(x0-28,y0+size/2);c.rotate(90)
        txt(c,0,0,'Treated mortality (%)',7.8,f='middle');c.restoreState()
    block(c,50,195,12,7,'#d5ece8')
    txt(c,68,195,'Attainable risks',7.6)
    circle(c,191,198,2.6,TEAL);txt(c,199,195,'Closest fit',7.6)
    circle(c,290,198,2.7,WARM);txt(c,298,195,'Observed risks',7.6)
    txt(c,482,195,'pp = percentage points',7.4,f='right')

def screen(c,source):
    with (source/'descriptive.csv').open()as f:
        rows=[q for q in csv.DictReader(f) if float(q['mortality_lower'])>.1]
    names={'Rapa_hi':'Rapa high','Rapa_mid':'Rapa mid','Rapa_lo':'Rapa low',
        'rapa_hi_continuous':'Rapa continuous','rapa_hi_cycle':'Rapa alternating','rapa_hi_start_stop':'Rapa limited',
        'RaAc_9':'Rapa + ACA (9)','RaAc_16':'Rapa + ACA (16)','MetRapa':'Rapa + metformin',
        'ACA':'ACA','ACA_mid':'ACA mid','ACA_hi':'ACA high','ACA_lo':'ACA low','PB125':'PB125'}
    assert len(rows)==15
    rows.sort(key=lambda q:(q['family']=='other',-float(q['measured'])))
    def xx(v):return 138+4.89*(30+v)
    for tick in range(-20,31,10):
        col=INK if tick==0 else FAINT
        line(c,xx(tick),14,xx(tick),186,col,.9 if tick==0 else .5)
        txt(c,xx(tick),4,str(tick),7.4,cl=col if tick==0 else GREY,f='middle')
    txt(c,3,194,'Year  /  arm',7.7,'labelB',INK)
    circle(c,139,197,2.75,INK)
    txt(c,147,194,'As recorded',7.4)
    circle(c,223,197,2.7,'#ffffff',TEAL)
    txt(c,231,194,'Missing weights and ±0.5 g',7.4)
    txt(c,488,194,'Signed excess, pp',7.4,f='right')
    for i,r in enumerate(rows):
        y=180-i*10.7-(6 if i>=9 else 0)
        if i==9:line(c,1,y+8,WIDTH-4,y+8)
        txt(c,3,y-2.55,r['year'],7.45,'label',GREY)
        txt(c,32,y-2.55,names[r['arm']],7.52,'labelB' if i<9 else 'label',INK)
        x=xx(float(r['measured'])*100);u=xx(float(r['with_both'])*100)
        assert 130<=u<=x<=482
        line(c,u,y,x,y,'#779d9f',1.0)
        circle(c,x,y,2.55,INK);circle(c,u,y,2.42,'#ffffff',TEAL)
    txt(c,132,4,'0 = contrast boundary',6.3,f='right')

def draw(c,name,source,x=0,y=0,scale=1):
    c.saveState();c.translate(x,y);c.scale(scale,scale)
    {'contrast':contrast,'region':region,'screen':screen}[name](c,source)
    c.restoreState()
def standalone(source,dest):
    for n,h in HEIGHT.items():
        c=Canvas(str(dest/(n+'.pdf')),pagesize=(WIDTH,h),invariant=True)
        c.setAuthor('Anton Standrik');c.setTitle('Figure · '+n)
        draw(c,n,source)
        c.showPage();c.save()

if __name__=='__main__':
    import sys
    plots,font_dir,out=(Path(name).resolve() for name in sys.argv[1:])
    if not plots.is_dir() or not font_dir.is_dir() or out.exists():
        raise ValueError('Use a results directory, a font directory and a new destination')
    out.mkdir(mode=0o700,parents=True)
    fonts(font_dir)
    standalone(plots,out)
