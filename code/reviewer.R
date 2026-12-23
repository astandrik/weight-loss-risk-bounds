# Review addendum. Uses the raw cases parsed by screen.R and independent formulas.
stopifnot(exists("d0"),exists("d"))
readfile <- function(f) read.csv(file.path(d,paste0(f,'.csv')),check.names=FALSE)
number <- function(f) vapply(strsplit(as.character(f),"/",fixed=TRUE),function(q) {
    if (q[1]=="never")return(Inf)
    if (length(q)==2)as.numeric(q[1])/as.numeric(q[2]) else as.numeric(q[1])
  },numeric(1))
cutoffs <- function(col) number(strsplit(col,"|",fixed=TRUE)[[1]])
cells <- c("f_TJL","f_UM","f_UT","m_TJL","m_UM","m_UT")
d0$cell <- paste(d0$sex,d0$site,sep='_')
d0$loss <- with(d0,round(1-b/a,12))
counts <- readfile("screen_counts")
omit <- readfile("screen_omissions")
cert <- readfile("exact_primary")
cdf <- readfile("loss_distributions")
early <- readfile("entry_cost")
tot <- readfile("tie_summary")
transported <- readfile("transport_cells")
subsets <- readfile("population_scenarios")
ties <- readfile("resolved_ties")
stopifnot(nrow(counts)==93*12,nrow(omit)==73*8,nrow(cert)==4,nrow(early)==190,
          nrow(tot)==2,nrow(transported)==12,nrow(subsets)==16,nrow(ties)==10)
# All 93 pairs, including excluded pairs, and every one-site deletion.
for(i in seq_len(nrow(ar))) {
  y <- ar$year[i]; active <- ar$code[i]
  r <- subset(d0,year==y & code %in% c(control,active))
  sub <- subset(counts,year==y & comparison==active)
  ref <- subset(reference,year==y & arm==active)
  stopifnot(nrow(sub)==12,all(sub$selected==as.integer(ref$omitted=='')))
  for(j in seq_len(12)) {
    u <- r[r$cell==sub$cell[j] & r$code==sub$arm[j],]
    post <- u$age>730
    pair <- post & u$can
    check(c(nrow(u),sum(post),sum(pair),sum(u$lo[pair]),sum(u$hi[pair]-u$lo[pair]),
            sum(u$lo[post]),sum(u$hi[post]-u$lo[post]),sum(!post & !u$dead),sum(!post & u$dead==1)),
          as.numeric(sub[j,c("original","observed","paired","deaths","unknown","more_deaths",
                            "more_unknown","early_removed","early_endpoint")]))
  }
  if(!sub$selected[1])next
  rr <- subset(omit,year==y & arm==active)
  stopifnot(nrow(rr)==8)
  for(j in 1:8) {
    u <- r[r$age>730 & r$site!=rr$omit[j],]
    strict <- rr$case[j]=='recorded'
    if(strict)u <- u[u$can,]
    mat <- sapply(unique(u$cell),function(k) {
      p <- subset(u,cell==k & code==control)
      q <- subset(u,cell==k & code==active)
      c(mean(p$lo)-mean(q$hi),mean(p$hi)-mean(q$lo),excess(p,q,if(strict)0 else .5))
    })
    check(c(sum(u$code==control),sum(u$code==active),rowMeans(mat),mean(mat[1,]-mat[3,])),
          as.numeric(rr[j,c('nc','nt','lo','hi','signed','cap')]))
  }
}
cat("PASS: 1116 raw cell counts and 584 signed residuals across omissions and samples.\n")

# Evaluate a six-threshold vector, preserving ties.
means <- function(u,arms,cuts) vapply(arms,function(g) {
  w <- u[u$code==g,]
  mean(tapply(w$loss>=round(cuts[match(w$cell,cells)],12),w$cell,mean))
},numeric(1))
tri <- readfile("C2007_exact")
dat <- subset(d0,year==2007 & age>730 & can)
arms <- c(control,"Cur","GTE","MCTO","OAA","Res")
stopifnot(nrow(tri)==45,all(dat$lo[dat$code %in% arms]==dat$hi[dat$code %in% arms]))
for(u in combn(arms,2,simplify=FALSE)) {
  v <- tri[tri$arm1==u[1] & tri$arm2==u[2],]
  w <- number(v$mass)
  stopifnot(nrow(v)==3,all(w>=0),abs(sum(w)-1)<1e-12)
  points <- vapply(v$cuts,function(x)means(dat,u,cutoffs(x)),numeric(2))
  check(points,rbind(number(v$x),number(v$y)))
  truth <- sapply(u,function(k)with(dat[dat$code==k,],mean(tapply(lo,cell,mean))))
  check(truth,drop(points%*%w))
  check(truth,c(number(v$target_x[1]),number(v$target_y[1])))
}
cat("PASS: C2007, complete binary endpoints, all 15 pairs, 45 threshold vertices.\n")

for (y in c(2009,2015)) {
  active <- if(y==2009)'Rapa_hi' else 'rapa_hi_continuous'
  pair <- c(control,active)
  full <- subset(d0,year==y & code %in% pair)
  r <- subset(full,age>730 & can)
  tab <- subset(cdf,year==y)
  ct <- subset(cert,year==y)
  actual <- c(with(r[r$code==control,],mean(tapply(lo,cell,mean))),
              with(r[r$code==active,],mean(tapply(hi,cell,mean))))
  # Verify all support points and both mixture weights in each cohort.
  for(j in 1:2) {
    q <- ct[j,]
    lambda <- number(q$lambda_c)
    vec <- c(lambda,lambda-1)
    v1 <- means(r,pair,cutoffs(q$v1cuts)); v2 <- means(r,pair,cutoffs(q$v2cuts))
    check(c(v1,v2),number(as.vector(unlist(q[c('v1c','v1t','v2c','v2t')]))))
    check(actual,number(c(q$control,q$treatment)))
    alpha <- number(q$weight_on_v1)
    stopifnot(alpha>=0,alpha<=1)
    b <- if(q$objective=='drift')number(q$minimum) else 0
    mix <- (1-b)*(alpha*v1+(1-alpha)*v2)+c(b,0)
    check(mix,number(c(q$fitted_c,q$fitted_t)))
    gap <- if(b>0)0 else number(q$minimum)
    check(actual-mix,c(gap,-gap))
    h <- mean(vapply(cells,function(k) {
      p <- r$loss[r$cell==k & r$code==control]
      t <- r$loss[r$cell==k & r$code==active]
      ix <- c(-Inf,unique(c(p,t)))
      max(lambda*(1-ecdf(p)(ix))+(lambda-1)*(1-ecdf(t)(ix)))
    },numeric(1)))
    check(c(h,h,h),c(sum(v1*vec),sum(v2*vec),number(q$support)))
    check(sum(actual*vec)-(1-b)*h-b*lambda,gap)
  }
  summary <- sapply(cells,function(k) {
    dat <- tab[tab$cell==k,]
    z <- sort(unique(r$loss[r$cell==k]),decreasing=TRUE)
    check(z,number(dat$z_exact))
    p <- r$loss[r$cell==k & r$code==control]
    t <- r$loss[r$cell==k & r$code==active]
    np <- tabulate(match(p,z),length(z)); nt <- tabulate(match(t,z),length(z))
    check(c(np,nt,cumsum(np),cumsum(nt)),unlist(dat[c("c_at","t_at","c_tail","t_tail")]))
    s <- cumsum(np/length(p)-nt/length(t))
    check(s,number(dat$signed_value))
    train <- subset(d0,year==4024-y & code==control & cell==k & can & age>730 & hi==lo)
    prob <- function(g) {
      u <- train[(train$loss>=.1)==g,]
      if(!nrow(u))u <- train
      (sum(u$hi)+.5)/(nrow(u)+1)
    }
    b <- subset(transported,target==y & cell==k)
    diff <- mean(p>=.1)-mean(t>=.1)
    check(c(prob(FALSE),prob(TRUE),prob(TRUE)>=prob(FALSE),diff,diff*(prob(TRUE)-prob(FALSE))/6),
          as.numeric(b[c("p_below","p_above","sign","prevalence_control_minus_treated","contribution")]))
    c(sum(np*nt>0),sum(np*nt),sum(np[nt>0]),sum(nt[np>0]),
      sum(abs(np/length(p)-nt/length(t)))/2,max(0,s))
  })
  check(c(rowSums(summary[1:4,]),rowMeans(summary[5:6,])),
        as.numeric(tot[tot$year==y,c('keys','joint_pairs','control_in_ties','treated_in_ties','tv','cap')]))
  # Independently compute the untie and binning effects by scanning all supporting slopes.
  for (ii in which(ties$year==y)) {
    s <- ties[ii,]
    bins <- switch(s$mode,percent=100,"5pp"=20,"10pp"=10,0)
    radius <- number(s$marker_radius)
    grids <- lapply(cells,function(k) {
      ax <- r$loss[r$cell==k & r$code==control]+radius
      bx <- r$loss[r$cell==k & r$code==active]-radius
      if(bins>0) {
        ax <- floor(round(ax*bins,8))/bins
        bx <- floor(round(bx*bins,8))/bins
      }
      z <- sort(unique(c(ax,bx)),decreasing=TRUE)
      p <- tabulate(match(ax,z),length(z))/length(ax)
      t <- tabulate(match(bx,z),length(z))/length(bx)
      xx <- c(0,cumsum(p)); yy <- c(0,cumsum(t))
      hull <- chull(xx,yy);hull <- c(hull,hull[1])
      list(p=p,t=t,x=xx,y=yy,w=c(diff(yy[hull])/diff(xx[hull]+yy[hull]),t/(t+p)))
    })
    grid <- sort(unique(c(.5,0,1,unlist(lapply(grids,function(k)k$w)))))
    grid <- grid[is.finite(grid)&grid>=0&grid<=1]
    h <- Reduce("+",lapply(grids,function(g) {
      vapply(grid,function(lambda)max(lambda*g$x-(1-lambda)*g$y),numeric(1))
    }))/6
    f <- Reduce("+",lapply(grids,function(g) {
      vapply(grid,function(lambda)sum(pmax(0,lambda*g$p-(1-lambda)*g$t)),numeric(1))
    }))/6
    best <- function(b,e)max(0,grid*actual[1]-(1-grid)*actual[2]-(1-b-e)*h-b*grid-e*f)
    check(c(2*h[grid==.5],2*f[grid==.5],best(0,0),best(.1,0),best(0,.1),best(.05,.05)),
          as.numeric(s[c('cap','V','ideal','arm10','fall10','each5')]))
  }
  cat("PASS:",y,"dual edges, levels, treatment allowances, distributions, ties and transported rates.\n")
}

# Independent construction. Physically append hypothetical observations to each cell,
# compute a fresh empirical CDF and combine local cost vectors in reverse cell order.
outcomes <- function(u,ct,k,i,j,radius) {
  p <- u[u$cell==k & u$code==control,]
  q <- u[u$cell==k & u$code==ct,]
  x <- c(1-(p$b-radius)/(p$a+radius),rep(1,i))
  z <- c(1-(q$b+radius)/(q$a-radius),rep(-100,j))
  x[is.na(x)] <- 1;z[is.na(z)] <- -100
  x <- round(x,12);z <- round(z,12)
  grid <- c(-Inf,x,z)
  cap <- max(ecdf(z)(grid)-ecdf(x)(grid))
  c(x1=sum(p$lo)/length(x),x2=sum(p$hi)/length(x),
    z1=(sum(q$lo)+j)/length(z),z2=(sum(q$hi)+j)/length(z),cap=cap)
}
for(y in c(2009,2015)) {
  active <- if(y==2009)'Rapa_hi' else 'rapa_hi_continuous'
  r <- subset(d0,year==y & code %in% c(control,active))
  base <- subset(r,age>730)
  earlier <- subset(r,age<=730 & dead==0)
  extras <- table(factor(earlier$cell,cells),factor(earlier$code,c(control,active)))
  for(l in which(subsets$year==y)) {
    z <- subsets[l,]; scenario <- z$mode
    observed <- if(startsWith(scenario,'day'))subset(base,age>as.numeric(sub('day','',scenario)))else base
    if(scenario %in% c('paired','round','day760','day800'))observed <- subset(observed,can)
    inc <- extras*as.numeric(startsWith(scenario,'reentry'))
    rad <- if(scenario %in% c('both','round','reentry_round')).5 else 0
    counts <- table(factor(observed$cell,cells),factor(observed$code,c(control,active)))+inc
    check(as.numeric(counts),as.numeric(strsplit(paste(z$c_cells,z$t_cells,sep="|"),"|",fixed=TRUE)[[1]]))
    check(c(colSums(counts),sapply(c(control,active),function(g)sum(observed$code==g & !observed$can))+
          colSums(inc),sapply(c(control,active),function(g)sum(observed$code==g & observed$lo!=observed$hi))),
          as.numeric(z[c('c_n','t_n','c_unable','t_unable','c_unknown','t_unknown')]))
    h <- rowMeans(sapply(cells,function(k)outcomes(observed,active,k,inc[k,1],inc[k,2],rad)))
    check(c(h,h[1]-h[4],h[2]-h[3],h[1]-h[4]-h[5]),
          as.numeric(z[c('c_lo','c_hi','t_lo','t_hi','cap','gap_lo','gap_hi','excess')]))
  }
  for(precision in c(0,.5)) {
    ref <- subset(early,year==y & err==precision)
    cost <- lapply(cells,function(k) {
      outer(0:extras[k,1],0:extras[k,2],Vectorize(function(i,j) {
        a <- outcomes(base,active,k,i,j,precision)
        (a[1]-a[4]-a[5])/6
      }))
    })
    vec <- 0
    for(g in rev(cost)) {
      local <- tapply(g,row(g)+col(g),min)
      sumcost <- outer(vec,local,'+')
      vec <- as.numeric(tapply(sumcost,row(sumcost)+col(sumcost),min))
    }
    check(vec,ref$signed)
    check(vec,number(ref$exact))
    check(seq_along(vec)-1,ref$entrants)
    for(i in seq_len(nrow(ref))) {
      idx <- matrix(as.integer(strsplit(ref$pairs[i],"[|:]")[[1]]),2,6)
      stopifnot(all(idx>=0),all(t(idx)<=extras),sum(idx)==i-1L)
      check(vec[i],sum(sapply(1:6,function(k)cost[[k]][idx[1,k]+1,idx[2,k]+1])))
    }
    need <- which(vec<=0)[1]-1L
    cat(sprintf("PASS: %d radius %g first nonpositive signed bound at %d/%d, before %.8f, at %.8f.\n",
                y,precision,need,nrow(earlier),vec[need],vec[need+1]))
  }
}
cat("PASS: 16 samples and 190 optimal hypothetical early-exit allocations.\n")
