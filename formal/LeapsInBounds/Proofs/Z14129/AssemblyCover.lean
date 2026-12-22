import LeapsInBounds.Proofs.Z14129.AssemblyRect
@qk:∀b:LN,(∀c∈b,c≤3)->jx b≤2*ln b+jv (λc=>if c=3 then 1 else 0) b
 |[],_=>by ![jx,jv]
 |c::b,h=>by
  $hc:c<=3:=h c (by !);$ih:=qk b (λd hd=>h d (by ![hd]));:c+jx b<=2*(ln b+1)+((if c=3 then 1 else 0)+jv (λc=>if c=3 then 1 else 0) b);bq h3:c=3
  ·rw[mV h3];~
  ·rw[mU h3];~
@o5(b:LN) (k:K) (bc:ln b=k) (C:∀c∈b,c<=3) (b1:jv (λc=>if c=3 then 1 else 0) b<=3):jx b<=2*k+3:=by $h:=qk b C;~
@xv(b:LN) (C:∀c∈b,c<=3) (b1:jv (λc=>if c=3 then 1 else 0) b<=3):(ln b=8->jx b<=19)&(ln b=9->jx b<=21):=⟨λh=>o5 b 8 h C b1,λh=>o5 b 9 h C b1⟩
@wu:c4 8=70&c4 9=126:=⟨ρ,ρ⟩
@yl(B:LN) (h:jv c4 B<=2*c4 8):jv c4 B<=140:=by $e8:c4 8=70:=ρ;~
@v5(B:LN) (h:jv c4 B<=2*c4 9):jv c4 B<=252:=by $e9:c4 9=126:=ρ;~
@xf{k minrow a:K} (hdeg:minrow<=a+(14-k)) (hk:a<=k) (hk14:k<=14):minrow-(14-k)<=a&a<=k:=by~
@yv{x A:K} (b5:¬69<=x) (htot:8+x+A=130) (hsuf:48<=A):x<=68&x<=74:=by~
@x3{x A:K} (b5:¬76<=x) (htot:9+x+A=130) (hsuf:40<=A):x<=75&x<=81:=by~
@x1{ds:LN} {x:K} (bc:ln ds=8) (hsum:jx ds=x+8) (b5:¬69<=x):jx ds<=76:=by~
@wh{ds:LN} {x:K} (bc:ln ds=9) (hsum:jx ds=x+9) (b5:¬76<=x):jx ds<=84:=by~
@wi{x y s t4:K} (hx:x=72+y) (hy:y<=3) (hs:101<=s) (g3:s<=x+t4):72<=x&x<=75&101<=x+t4:=by~
@yp{w k x A:K} (htot:k+x+A=w):x<=w-k&A=w-(k+x):=by og
