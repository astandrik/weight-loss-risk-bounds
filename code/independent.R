# Independent base-R reconstruction from raw worksheet XML, without the Python parsers.
options(warn=2)
args <- commandArgs(trailingOnly=TRUE)
stopifnot(length(args)==2)
inp <- file.path(args[1],'ITP_bodyweight_all_cohorts.xlsx')
d <- args[2]
path <- 'xl/worksheets/sheet1.xml'
tab <- unzip(inp,list=TRUE)
rawsize <- tab$Length[match(path,tab$Name)]
stopifnot(rawsize>0,rawsize<100000000)
cc <- unz(inp,path,open="rb")
xml <- rawToChar(readBin(cc,"raw",rawsize))
close(cc)
rows <- strsplit(xml,'</row>',fixed=TRUE)[[1]]
rm(xml)
stopifnot(length(rows)==36975)
rows <- rows[grepl('>C2009<|>C2015<',rows)]
stopifnot(length(rows)==4956)
field <- function(key) {
  pat <- paste0('<c r="',key,'[0-9]+"[^>]*>(?:<is><t>|<v>)([^<]+)<')
  z <- regexec(pat,rows,perl=TRUE)
  vapply(regmatches(rows,z),function(a) if(length(a)<2) NA_character_ else a[2],character(1))
}
for (k in c(2009,2015)) {
  stopifnot(sum(field('B')==paste0('C',k))==if(k==2009)2332 else 2624)
}
ages <- as.integer(field('P'))
event <- as.integer(field('O'))
mass <- sapply(c('I','J','K','L'),function(k) as.numeric(field(k)))
mass[mass<10 | mass>100] <- NA_real_
bad <- rowSums(!is.na(mass) & outer(ages,c(183,365,548,730),function(x,y) x+31<y))>0
mass[bad,] <- NA_real_
cases <- data.frame(id=field('E'),year=as.integer(sub('C','',field('B'))),
                    cell=paste(field('D'),field('C'),sep='_'),arm=field('F'),
                    age=ages,death=event,w0=mass[,3],w=mass[,4])
stopifnot(!anyDuplicated(cases[,c('year','id')]))
cases$D <- with(cases,ifelse(age>=1000 & death==0,0,ifelse(death==0,NA,as.integer(age<=1000))))
cases$z <- 1-cases$w/cases$w0
fits <- read.csv(file.path(d,'fit.csv'))
reference <- read.csv(file.path(d,'pairs.csv'))
ses <- read.csv(file.path(d,'inference.csv'))
cnt <- read.csv(file.path(d,'counts.csv'))
rr <- read.csv(file.path(d,'binary.csv'))
test <- function(a,b,eps=1e-9) {
  if(!all(is.finite(a)) || !all(is.finite(b)) || length(a)!=length(b) || max(abs(a-b))>eps) {
    print(list(got=a,expected=b))
    stop("Numerical discrepancy")
  }
}
subset_arm <- function(y,a,s,limit,missing) {
  x <- cases[cases$year==y & cases$arm==a & cases$age>limit & cases$cell==s,]
  if(missing) x else x[!is.na(x$z),]
}
for(i in 1:nrow(cnt)) {
  r <- cnt[i,]
  aa <- subset(cases,year==r$year & arm==r$arm & (cell==r$cell | r$cell=='overall'))
  bb <- subset(aa,age>730 & !is.na(z))
  test(c(nrow(aa),sum(aa$age>730),nrow(bb),sum(bb$z>=.1-1e-13),sum(bb$D==1,na.rm=TRUE),sum(is.na(bb$D))),
       as.numeric(r[,c('start','alive','paired','loss10','death','censored')]))
}
cat("Source: 4,956 rows, 56 margin checks\n")
# Each cut provides CDF tail means for each arm. Change of support slope occurs only
# at a normal to an edge of the convex hull or at one of the unrestricted atom ratios.
process <- function(a,b,pr,bin) {
  ca <- 1-(a$w-pr)/(a$w0+pr)
  tr <- 1-(b$w+pr)/(b$w0-pr)
  if(bin>0) {
    ca <- floor(round(ca*bin,10))/bin
    tr <- floor(round(tr*bin,10))/bin
  }
  ca <- round(ca,12)
  tr <- round(tr,12)
  mc <- is.na(ca)
  mt <- is.na(tr)
  ca[mc] <- 1
  tr[mt] <- -100
  u <- sort(unique(c(ca,tr)),decreasing=TRUE)
  c1 <- tabulate(match(ca,u),length(u))/length(ca)
  t1 <- tabulate(match(tr,u),length(u))/length(tr)
  x <- c(0,cumsum(c1)); y <- c(0,cumsum(t1))
  h <- chull(x,y); h <- c(h,h[1])
  l <- diff(y[h])/diff(x[h]+y[h])
  if(pr>0) {
    c1 <- c(0,1);t1 <- c(1,0)
  }
  list(xs=x,ys=y,br=c(l,t1/(c1+t1)),c1=c1,t1=t1,ca=ca,tr=tr,
    dc=ifelse(is.na(a$D),0,a$D),dt=ifelse(is.na(b$D),1,b$D),sex=substr(a$cell[1],1,1))
}
# Independent block product calculation by evaluating all cutoffs directly.
elog <- function(obj,block) {
  sz <- vapply(obj,function(o) if(block=='unit')1 else if(block=='four')4 else if(block=='eight')8 else if(o$sex=='f')4 else 3,numeric(1))
  lam <- seq(.05,.95,.05)*min(mapply(function(o,k) 6*min(length(o$ca),length(o$tr))/k,obj,sz))
  sums <- rep(0,length(lam))
  for(j in seq_along(obj)) {
    v <- obj[[j]]; k <- sz[j]
    cu <- c(Inf,unique(c(v$ca,v$tr)))
    aa <- v$dc-outer(v$ca,cu,">=")
    bb <- outer(v$tr,cu,">=")-v$dt
    sums <- sums+vapply(lam,function(w) {
      fac <- function(mat) colSums(log1p(mat*(w*k/(6*nrow(mat)))))/k
      min(fac(aa)+fac(bb))
    },numeric(1))
  }
  cr <- function(a) {
    terms <- sums-lam*a
    max(terms)+log(mean(exp(terms-max(terms))))
  }
  un <- function(n) uniroot(function(a)cr(a)-log(20*n),c(-20,20),tol=1e-12)$root
  c(exp(cr(0)),un(1),un(2),un(73))
}
nfit <- 0;ni <- 0
for(y in c(2009,2015)) {
  a <- if(y==2009)'Rapa_hi' else 'rapa_hi_continuous'
  for(tag in c('paired','alive','round','both','day760','bin5','bin10')) {
    pris <- if(tag %in% c('round','both')).5 else 0
    bin <- if(tag=='bin5')20 else if(tag=='bin10')10 else 0
    miss <- tag %in% c('alive','both')
    day <- if(tag=='day760')760 else 730
    panels <- lapply(sort(unique(cases$cell)),function(s) {
        ctrl <- subset_arm(y,'Control',s,day,miss)
        arm <- subset_arm(y,a,s,day,miss)
        process(ctrl,arm,pris,bin)
    })
    grid <- sort(unique(c(0,.5,1,unlist(lapply(panels,function(z)z$br)))))
    grid <- grid[is.finite(grid) & grid>=0 & grid<=1]
    coef <- t(vapply(grid,function(lam){
        out <- sapply(panels,function(q) c(
            max(lam*q$xs-(1-lam)*q$ys),
            sum(pmax(0,lam*q$c1-(1-lam)*q$t1)),
            lam*mean(q$dc)-(1-lam)*mean(q$dt)))
        rowMeans(out)
    },numeric(3)))
    dom <- coef[,1];free <- coef[,2];truth <- coef[,3]
    drift <- (truth-dom)[grid-dom>1e-10]/(grid-dom)[grid-dom>1e-10]
    best <- function(b,e)max(0,truth-(1-b-e)*dom-b*grid-e*free)
    values <- c(error=best(0,0),drift=max(0,drift),epsilon=best(0,.05),both=best(.05,.05),
                shift=best(.05,0),free=best(0,1))
    data <- subset(fits,year==y & sample==tag & arms=='primary' & outcomes=='box')
    # The primal target rectangle entirely favors controls in these two comparisons.
    test(values[data$criterion],data$upper,2e-9)
    nfit <- nfit+nrow(data)
    if(bin==0) {
      cas <- switch(tag,round='rounding',both='alive_round',tag)
      s <- subset(reference,year==y & scenario==cas & drop=='none')
      at <- which(grid==.5)
      test(c(2*dom[at],2*free[at],2*truth[at]),c(s$cap,s$tv,s$gap_lo))
    }
    for(blockid in c('unit','four','housing','eight')) {
      ref <- subset(ses,year==y & sample==tag & block==blockid)
      if(nrow(ref)>0) {
        test(elog(panels,blockid)/c(ref$evalue,1,1,1),c(1,ref$product_1,ref$product_2,ref$product_73),1e-8)
        ni <- ni+1
      }
    }
    if(tag=='paired')cat(y,sprintf('contrast floor %.8f  calibration %.8f  drift %.8f\n',
                          2*(truth[grid==.5]-dom[grid==.5]),values['error'],values['drift']))
  }
  z <- sapply(unique(cases$cell),function(j){
    ct <- subset_arm(4024-y,'Control',j,730,FALSE)
    ct <- ct[!is.na(ct$D),]
    sm <- function(r) (sum(r$D)+.5)/(nrow(r)+1)
    ctrl <- subset_arm(y,'Control',j,730,FALSE)
    arm <- subset_arm(y,a,j,730,FALSE)
    predict1 <- function(u) {
      h <- function(k){w <- ct[(ct$z>=.1-1e-13)==k,]
                       if(nrow(w)>0)sm(w)else sm(ct)}
      ifelse(u$z>=.1-1e-13,h(TRUE),h(FALSE))
    }
    diff <- function(y) (predict1(ctrl)-y)^2-(sm(ct)-y)^2
    y0 <- ifelse(is.na(ctrl$D),0,ctrl$D)
    y1 <- ifelse(is.na(ctrl$D),1,ctrl$D)
    c(mean(predict1(ctrl))-mean(predict1(arm)),mean(pmin(diff(y0),diff(y1))),mean(pmax(diff(y0),diff(y1))))
  })
  p <- subset(rr,year==y)
  test(rowMeans(z),c(p$predicted,p$change_brier_low,p$change_brier_high))
}
stopifnot(nfit==76,ni==32)
cat('PASS:',nfit,'two-arm risk comparisons,',ni,'block settings, both prediction directions\n')

# Global slope verification using a concave piecewise-linear value function.
# Slopes in the order restriction are unconstrained in sign.
valfun <- function(w,step) {
  x <- c(0,1);v <- c(0,w[1])
  for(j in seq_along(step)) {
    h <- step[j]
    mx <- which.max(v)
    if(h>=1) {
      x <- c(0,1);v <- max(v)+w[j+1]*x
    } else {
      left <- x[seq_len(mx)]-h
      right <- x[mx:length(x)]+h
      xx <- c(0,left[left>0],right[right<1],1)
      xx <- xx[c(TRUE,diff(xx)>0)]
      # Restrict the maximizer at the previous knot to the feasible interval.
      y <- pmax(xx-h,pmin(xx+h,x[mx]))
      a <- pmax(1L,findInterval(y,x,rightmost.closed=TRUE,all.inside=TRUE))
      v <- v[a]+(v[a+1L]-v[a])*(y-x[a])/(x[a+1L]-x[a])+w[j+1]*xx
      x <- xx
    }
  }
  max(v)
}
test(valfun(c(1,-1),.3),.3)
test(valfun(c(-1,1,-1),c(.45,.12)),.12)
test(valfun(c(.25,-.5,.25),c(.4,.8)),.3)
slopes <- read.csv(file.path(d,'slope.csv'))
for(y in c(2009,2015)) {
  a <- if(y==2009)'Rapa_hi'else 'rapa_hi_continuous'
  dat <- lapply(sort(unique(cases$cell)),function(s) {
    p <- subset_arm(y,'Control',s,730,FALSE)
    q <- subset_arm(y,a,s,730,FALSE)
    ca <- round(p$z,12);tr <- round(q$z,12)
    marker <- sort(unique(c(ca,tr)))
    list(delta=diff(marker),cx=tabulate(match(ca,marker),length(marker))/length(ca),
         tx=tabulate(match(tr,marker),length(marker))/length(tr),
         cmean=mean(p$D==1 & !is.na(p$D)),tmean=mean(q$D==1 | is.na(q$D)))
  })
  leftover <- function(p,L) {
    mean(vapply(dat,function(k) {
      p*k$cmean-(1-p)*k$tmean-valfun(p*k$cx-(1-p)*k$tx,L*k$delta)
    },numeric(1)))
  }
  fit_contrast <- uniroot(function(x) leftover(.5,x),c(0,80),tol=1e-8)$root
  # Every risk pair in the square between a reachable ordered pair and its
  # diagonal projection is obtained by affine compression toward a constant.
  fit_levels <- uniroot(function(x) {
    optimize(function(q)leftover(q,x),c(0,1),maximum=TRUE,tol=5e-10)$objective
  },c(0,80),tol=2e-7)$root
  test(c(fit_contrast,fit_levels),slopes$lower[slopes$year==y],eps=2e-5)
  cat(sprintf("Independent slopes %d  %.5f  %.5f\n",y,fit_contrast,fit_levels))
}

contrasts <- read.csv(file.path(d,"conditional.csv"))
for(i in seq_len(nrow(contrasts))) {
  ref <- contrasts[i,]
  diffs <- sapply(unique(cases$cell), function(k) {
    a <- subset_arm(ref$year,ref$arm,k,730,FALSE)
    loss <- a$w*10<=a$w0*9+1e-9
    diff <- function(d) mean(d[loss],na.rm=TRUE)-mean(d[!loss],na.rm=TRUE)
    c(diff(ifelse(is.na(a$D),!loss,a$D)),diff(ifelse(is.na(a$D),loss,a$D)),diff(a$D),min(sum(loss),sum(!loss)))
  })
  test(c(rowMeans(diffs)[1:3],min(diffs[4,])),as.numeric(ref[,c('lo','hi','complete','smallest')]))
}
cat('PASS: four within-arm complete-case and endpoint contrasts\n')
