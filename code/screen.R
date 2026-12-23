# Independent full screen, with a streaming column parser and explicit count tables.
options(warn=2)
args <- commandArgs(trailingOnly=TRUE)
stopifnot(length(args)==2)
d <- args[2]
path <- file.path(args[1],"ITP_bodyweight_all_cohorts.xlsx")
sheet <- 'xl/worksheets/sheet1.xml'
ix <- unzip(path,list=TRUE)
bytes <- ix$Length[match(sheet,ix$Name)]
stopifnot(bytes<100000000)
h <- unz(path,sheet,open='rb')
x <- rawToChar(readBin(h,'raw',bytes));close(h)
cell <- function(k) {
  pattern <- paste0('<c r="',k,'[0-9]+"[^>]*>(<is><t[^>]*>|<v>)[^<]+')
  z <- regmatches(x,gregexpr(pattern,x,perl=TRUE))[[1]]
  ns <- as.integer(sub(paste0('<c r="',k,'(\\d+)".*'),'\\1',z,perl=TRUE))
  stopifnot(!anyDuplicated(ns),ns[1]==1,all(ns<=36974))
  a <- rep(NA_character_,36974);a[ns] <- sub('^.*>','',z)
  a[-1L]
}
d0 <- data.frame(year=as.integer(sub('C','',cell('B'))),site=cell('C'),sex=cell('D'),
                 id=cell('E'),code=cell('F'),start=as.integer(sub('^([0-9]+).*','\\1',cell('H'))),
                 dead=as.integer(cell('O')),age=as.integer(cell('P')))
stopifnot(nrow(d0)==36973,!anyDuplicated(d0[,c('year','id')]),all(d0$dead%in%0:1))
bw <- sapply(c('I','J','K','L'),function(k)as.numeric(cell(k)))
bw[bw<10 | bw>100] <- NA_real_
late <- rowSums(!is.na(bw) & outer(d0$age+31,c(183,365,548,730),'<'))>0
d0$a <- ifelse(late,NA_real_,bw[,3])
d0$b <- ifelse(late,NA_real_,bw[,4])
d0$cell <- paste(d0$site,d0$sex)
d0$can <- !is.na(d0$a)&!is.na(d0$b)
d0$lo <- as.integer(d0$age<=1000&d0$dead==1)
d0$hi <- as.integer(d0$age<1000 | d0$lo==1)
control <- 'Control'
ar <- unique(d0[d0$code!=control,c('year','code')])
stopifnot(nrow(ar)==93,length(d0$start[d0$code=="Prot"])==292,
          all(d0$start[d0$code=="Prot"]==10))
reference <- read.csv(file.path(d,'screen.csv'))
extended <- read.csv(file.path(d,'descriptive.csv'))
stopifnot(nrow(reference)==93,nrow(extended)==73)
sp <- sort(unique(d0$cell))
comparisons <- list()
check <- function(x,y) stopifnot(length(x)==length(y),max(abs(x-y))<1e-9)
excess <- function(p,q,tol) {
  u <- round(1-(p$b-tol)/(p$a+tol),12)
  v <- round(1-(q$b+tol)/(q$a-tol),12)
  u[is.na(u)] <- 2
  v[is.na(v)] <- -100
  # Extremize a difference of empirical distribution functions at pooled values.
  grid <- unique(c(u,v))
  ec <- ecdf(u)
  et <- ecdf(v)
  cap <- max(0,et(grid)-ec(grid))
  mean(p$lo)-mean(q$hi)-cap
}
for(i in seq_len(nrow(ar))) {
  y <- ar$year[i];arm <- ar$code[i]
  w <- d0[d0$year==y & d0$code%in%c(arm,control),]
  known <- w[w$age>730,]
  start <- w$start[w$code==arm]
  measured <- known[known$can,]
  n <- table(factor(measured$code,c(control,arm)),factor(measured$cell,sp))
  keep <- all(!is.na(start) & start<=24) && min(n)>=5
  ref <- reference[reference$year==y & reference$arm==arm,]
  stopifnot(nrow(ref)==1,keep==(ref$omitted==''),min(n)==ref$min_n)
  check(unname(rowSums(n)),c(ref$nC,ref$nT))
  if(!keep)next
  extra <- extended[extended$year==y&extended$arm==arm,]
  stopifnot(nrow(extra)==1)
  xmean <- sapply(sp,function(s) {
    p <- known[known$cell==s&known$code==control,]
    q <- known[known$cell==s&known$code==arm,]
    c(excess(p[p$can,],q[q$can,],0),excess(p[p$can,],q[q$can,],.5),excess(p,q,0),excess(p,q,.5))
  })
  got <- rowMeans(xmean)
  check(got,as.numeric(extra[1,c("measured","rounding","observed_survivors","with_both")]))
  fam <- if(grepl('^rapa',tolower(arm)))'single'else if(grepl('^(MetRapa|RaAc_)',arm))'mixed'else 'other'
  stopifnot(fam==extra$family)
  comparisons[[length(comparisons)+1]] <- list(got=got,fam=fam)
}
stopifnot(length(comparisons)==73)
for(k in c(TRUE,FALSE)) {
  a <- do.call(rbind,lapply(Filter(function(e)(e$fam!='other')==k,comparisons),function(e)e$got))
  check(unname(colSums(a>0)),if(k)c(9,7,7,4)else c(5,0,3,0))
}
cat("PASS: 36,973 records, 93 decisions, 73 comparisons and 292 signed gaps from raw XML\n")
source("code/reviewer.R")
