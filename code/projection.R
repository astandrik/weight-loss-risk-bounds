# Run this after the raw Base-R checks. It also works from a standalone command.
args <- commandArgs(trailingOnly=TRUE)
if (!exists('cases')) source('code/independent.R')
path <- args[2]
read <- function(name)read.csv(file.path(path,name),colClasses=c(completion='character'))
f <- read('projection_values.csv')
coef <- read('projection_cuts.csv')
count <- 0L
for(y in c(2009,2015)) {
  ct <- if (y==2009)'Rapa_hi' else 'rapa_hi_continuous'
  group <- subset(cases,year==y & arm %in% c('Control',ct) & !is.na(z) & age>730)
  group <- group[order(group$cell,group$arm!= 'Control',seq_len(nrow(group))),]
  w <- 1/(6*ave(rep(1,nrow(group)),group$cell,group$arm,FUN=sum))
  heavy <- group$w0>=ave(group$w0,group$cell,FUN=median)
  loss <- group$w*10<=group$w0*9+1e-9
  labels <- list(all=rep(TRUE,nrow(group)),loss10=loss,under10=!loss,heavier=heavy,lighter=!heavy,
                 TJL=endsWith(group$cell,'TJL'),UM=endsWith(group$cell,'UM'),UT=endsWith(group$cell,'UT'))
  for (mode1 in c('all','loss','overlap','site')) {
    for(case1 in unique(coef$completion[coef$year==y])) {
      a <- subset(f,year==y & mode==mode1 & completion==case1)
      b <- subset(coef,year==y & mode==mode1 & completion==case1)
      stopifnot(nrow(a)==nrow(group),all(a$index==seq_len(nrow(group))),all(a$fit>=0 & a$fit<=1))
      truth <- group$D
      if(case1!='observed')truth[is.na(truth)] <- as.integer(strsplit(case1,'')[[1]])
      stopifnot(all(truth==a$observed))
      design <- t(sapply(b$label,function(s){
        id <- as.integer(substr(s,1,1));attr <- substring(s,3)
        weights <- w*labels[[attr]]*((group$arm==ct)==id)
        weights/sum(weights)
      }))
      achieved <- max(abs(design%*%(a$fit-truth)))
      direction <- b$signed/max(1,sum(abs(b$signed)))
      coeff <- drop(direction%*%design)
      cap <- 0
      for(k in unique(group$cell)) {
        ii <- which(group$cell==k)
        z <- round(group$z[ii],12)
        stopifnot(all(diff(a$fit[ii[order(z)]])>=-1e-11))
        stopifnot(all(tapply(a$fit[ii],z,function(v)diff(range(v)))<1e-11))
        cuts <- outer(z,sort(unique(z)),">=")
        cap <- cap+max(0,drop(coeff[ii]%*%cuts))
      }
      lower <- max(0,sum(coeff*truth)-cap)
      stopifnot(abs(achieved-b$upper[1])<2e-9,lower>=b$lower[1]-2e-9,lower<=achieved+2e-9)
      count <- count+1
    }
  }
}
stopifnot(count==20)
cat("PASS: 20 observed monotone fits. Independent subgroup means and optimality from threshold sums.\n")

# Same support check by signed threshold scan in each single arm.
binref <- read.csv(file.path(path,'support_bins.csv'))
stopifnot(nrow(binref)==4)
for (j in 1:4) {
  z <- binref[j,]
  u <- subset(cases,year==binref$year[j] & arm==binref$arm[j] & age>730 & !is.na(z))
  low <- u$z<.1-1e-13
  raw <- 1/table(u$cell)[u$cell]
  beta <- ifelse(low,raw/sum(raw[low]),-raw/sum(raw[!low]))
  threshold <- sum(sapply(unique(u$cell),function(k) {
    x <- u$z[u$cell==k]
    c <- beta[u$cell==k]
    max(0,cumsum(c[order(x,decreasing=TRUE)]))
  }))
  flex <- sum(pmax(beta,0))
  test(c(threshold,.95*threshold+.05*flex,.05*(flex-threshold),flex),
       c(z$b_only,z$e_only,z$difference,1))
}
cat("PASS: four design-only directional supports, independent single-arm scan.\n")

# Sharper distance check. This reads the original XML-derived records in base R.
# For the overlapping design the independent scan checks the sharp lower support.
# The separate fraction checker verifies all 64 primal mixtures.
exact <- read.csv(file.path(path,'summary_distance.csv'),colClasses=c(worst_mask='character'))
fraction <- function(s)vapply(strsplit(as.character(s),"/",fixed=TRUE),function(q){
    as.numeric(q[1])/if(length(q)==1)1 else as.numeric(q[2])
  },numeric(1))
stopifnot(nrow(exact)==4)
for (j in 1:4) {
  line <- exact[j,]
  yr <- line$year
  tr <- if(yr==2009)'Rapa_hi' else 'rapa_hi_continuous'
  sel <- cases[cases$year==yr & cases$arm %in% c('Control',tr) & cases$age>730 & !is.na(cases$z),]
  sel$heavy <- sel$w0>=ave(sel$w0,sel$cell,FUN=median)
  use <- sel[sel$arm==line$arm,]
  high <- 9*use$w0>=10*use$w-1e-9
  w <- 1/as.numeric(table(use$cell)[use$cell])
  bin <- cbind(!high,high,!use$heavy,use$heavy)*w
  W <- sweep(bin,2,colSums(bin),'/')
  p <- tapply(W[,1],use$cell,sum)
  q <- tapply(W[,2],use$cell,sum)
  vals <- sapply(c(0,1,q/(p+q)),function(t)sum(pmin(p*t,q*(1-t))))
  test(5*max(vals),line$bins_pp)
  d <- fraction(strsplit(line$signed,'|',fixed=TRUE)[[1]])
  u <- drop(W%*%d)
  test(sum(abs(d)),1)
  # With arbitrarily small widths, take the best within-tie order: positive first.
  z <- round(use$z,12)
  maxima <- sapply(unique(use$cell),function(k){
    ii <- which(use$cell==k)
    ord <- order(-z[ii],-u[ii])
    max(0,cumsum(u[ii[ord]]))
  })
  pattern <- as.numeric(strsplit(line$worst_mask,'',fixed=TRUE)[[1]])
  corner <- pattern[1+2*high+use$heavy]
  test(5*(sum(corner*u)-sum(maxima)),line$overlap_pp)
  test(sum(corner*u),sum(pmax(0,u)))
}
cat("PASS: all eight distances from sharp directional bounds by independent within-tie scans.\n")
