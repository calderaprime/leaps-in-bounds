import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyCand
open Nat List CC
pairReg pb pf
@rb{c:K}(v:c≠0):kc c<c&c=kc c+2^(ju c)&tb c (ju c)=ze&tb (kc c) (ju c)=zf&(∀j,j<ju c->tb c j=zf)&∀j,j≠ju c->tb (kc c) j=tb c j:=uq v
pair rF @ro(r d:K)(s:LN):∀m c (a:S9),tb c r=ze->a.j=d::s->(B9 (m+1) c a).2.1=ze->∃C B A,C<=m&ju B=r&tb B r=ze&A.j=d::s&(B9 (C+1) B A).2.1=ze&a.y<=A.y&∃p,A={a with y:=p}:=by
 ,m;iu m with
 |zero=>
  ,c a b q u;bq w:ju c=r
  · \⟨0,c,a,³ 0,w,b,q,u,³ _,a.y,by cs a;rfl⟩
  · $v:c≠0:=by
     ,h;rw[h]at b;!at b
    rc pb 0 c d s a v q u with ⟨-,h⟩|⟨-,-,h|h⟩
    · rw[nm]at h;!at h
    · rw[nm]at h;!at h
    · .⟨D,-,h⟩:=h.2;rw[nm]at h;!at h
 |succ m x=>
  ,c a b q u;bq w:ju c=r
  · \⟨m+1,c,a,³ _,w,b,q,u,³ _,a.y,by cs a;rfl⟩
  · $v:c≠0:=by
     ,h;rw[h]at b;!at b
    $E:tb (kc c) r=ze:=by rw[(rb v).2.2.2.2.2 r (λh=>w h.symm)];\b
    rc pb (m+1) c d s a v q u with ⟨-,h⟩|⟨-,-,h|h⟩
    · .⟨C,B,A,o,l,g,f,k,e,p,n⟩:=x (kc c) a E q h;\⟨C,B,A,nsl o,l,g,f,k,e,p,by sb n;cs a;rfl⟩
    · .⟨C,B,A,o,l,g,f,k,e,p,n⟩:=x (kc c) {a with y:=a.y+1+a.B} E q h.2;\⟨C,B,A,nsl o,l,g,f,k,nlt (by:a.y<=a.y+1+a.B;og) e,p,by sb n;cs a;rfl⟩
    · .⟨D,hpos',h⟩:=h.2;.⟨C,B,A,o,l,g,f,k,e,p,n⟩:=x (kc c) {a with y:=D} E q h;\⟨C,B,A,nsl o,l,g,f,k,nlt (by:a.y<=D;og) e,p,by sb n;cs a;rfl⟩
#print axioms rF
