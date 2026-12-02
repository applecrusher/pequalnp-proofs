import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130125__k10


lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''


def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def rows_I : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 63, 1, 2, 3, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 33, 34, 40, 48, 1, 2, 5, 6, 7, 8, 12, 13, 14, 16, 20, 21, 22, 28, 44, 1, 2, 3, 7, 8, 9, 10, 13, 14, 19, 26, 35, 41, 42, 3, 5, 6, 7, 9, 10, 12, 13, 14, 23, 30, 45, 1, 8, 9, 13, 16, 17, 19, 21, 24, 26, 28, 41, 49, 56, 3, 9, 10, 17, 18, 19, 23, 24, 26, 30, 51, 58, 5, 9, 12, 13, 17, 20, 21, 23, 24, 28, 30, 45, 7, 13, 14, 19, 21, 22, 23, 26, 28, 30, 1, 2, 8, 16, 33, 34, 35, 40, 41, 42, 44, 48, 49, 50, 56, 5, 6, 12, 20, 33, 34, 40, 44, 45, 48, 1, 5, 7, 13, 21, 33, 35, 41, 44, 45, 49, 2, 6, 7, 14, 22, 34, 35, 42, 44, 50, 3, 5, 6, 7, 23, 33, 34, 35, 45, 51, 3, 9, 10, 33, 34, 35, 40, 41, 42, 45, 51, 58, 6, 10, 12, 14, 30, 34, 40, 42, 44, 45, 58, 7, 13, 14, 35, 41, 42, 44, 45, 16, 20, 21, 22, 28, 44, 48, 49, 50, 56, 5, 17, 20, 21, 23, 33, 45, 48, 49, 51, 6, 18, 20, 22, 23, 30, 34, 48, 50, 51, 58, 7, 19, 21, 22, 23, 35, 49, 50, 51, 9, 17, 24, 33, 40, 41, 45, 48, 49, 51, 56, 58, 19, 26, 35, 41, 42, 49, 50, 51, 56, 58, 12, 20, 24, 28, 30, 40, 44, 45, 48, 56, 58, 13, 21, 28, 41, 44, 45, 49, 56, 14, 22, 26, 28, 30, 42, 44, 50, 56, 58, 23, 30, 45, 51, 58]
def xs_I : List ℕ := [0x6800d6200ad36bbba10dec849b400d57dd889bfd1122a22dc6da35b1db536d56889511137e007f800fffffffe003ff003fc007ffffe007ff0000007fffffffffffffffffe00000000, 0xdd6e01042d7a00ddf7b841082d977a6b6edfe1102244c576a407ba8480e5b7a7111a2225bfff80000ffc003ffffc00003ffffffffffff8000000007fe001ffe0007fffffe00000000, 0x38b66e36c000400e83d1743ec763a4008f23cc798f0801bbf769200911f9c0c47ddc04463ffffffff000003ffffffffffffff8007fffffffffc0007ffffe0000007ff8001fffc0000, 0xb6fb7bbf71ac750042010230f6fbd78c80310e21c48f09c37875c35e1dbe1af861e048783fffffffffffffc0000000003fffffff800000000000007fffffffffffffffffe00000000, 0xdf3d8dc7be3f86ef7bee7bdf008218010842104208f011fc3f87fc6fe0c003003e008f803fffffffffffffffffffffffc0000000000000000000007fffffffffff800000000000000, 0xe7c1f1f83fcff8f07c0f83e0f8fc1ff1f07c1f83f0ffe0004006007001001c004000f0003fffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0xf1
  | 5 => 0x6da
  | 6 => 0xa0c
  | 7 => 0x429
  | 8 => 0x37
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xfefeff1bfd816cb7fd244cddfc2343f1fb6a5b5ffad66f1bfa2e06c6f9f49ccdf9895cd0f8abdf87f860273df70685e8f6a37de9f46ce883ef40aa28ef268dd7eed15970eec6c07beea3b961ecd1bdccec56ba11e9918593e8c9c9c6e76c95a4e638df77e4d39216e3e7fd0cdfcfc2e2dde743f4ddd4d448dda0eb8bdd920f8ddce586a7dcdd1b24dbcaf0afda5de70fd77d59e9d7114fead54b9c73d41aad99d1ac7db9caa859a5c8e70a69c6bad1b0c5bcc1f3c4f2c3efc440c5cbc4388738bef87861beba303bbea343fabc56cd5eb779f2cfb6c5986ab4ce6a32b392e3c2b315f02eb30f9020b0aca2f4afb67158aebbd1f8ae5501afae2a587cadff7069adc482aaadc1ac38acaf05aeac1e8ebea65119cba6468b26a56ede19a5355b97a4d19687a2199b9ea1f16172a16bc413a140c3eba0883c04a06660ff9fa087539eef91709e57da6d9d84b5069bce2b239b07063599d886889922bef298867799982407e195aa09f394db92c09323c3d291ea36809102152d90b239e48da2f2208cec974e8b42162089e9caa689d95a9c8992589788719bcd880027e885f24b8f83149036819960cd8190557b80bfd74d7fd89a767d4929497ccb54347c7ea4c97c0ecd797ba5e5857a5909ad7a57cd097a3d4742764789b07642c1627594fa9074cc39a473769e897226387571ffef2071d546536e46635c6e0471376ceeecc46ba26eda6b8226bf6b4a13576979c521692d6dd669015c1668f4a97c687abd1f684630ff6695c6866604a9ed64ec3b5264137c0e628d29da614466665ec392565eb520395cf1d46a5cc527545c1b9a5d5adc83495a42dcdc59734d4a596e6952592bdba8588d4b8f57a9d94e570bb4b756dafe68540726ed52e67ac051e75baa5162400550d671ad500abf964fd2cb4c4f4204c34e7240764e59e3704d8448734d342e47499d396647dcee5547d35a124787b9ee4778a27e46ea26da46d1068a44d5e68d4314134f4199723140176fd73f45b9da3e02bae03dd65bc13d7ea0dd3d3068b93b5411493aff0d273ac014973a3e026538fdb3c835cdfd8135aadcf7339f57f332ecc8d3325f146431cebf9931798b32301e52dc2f43546b2f2d14962ccb1fa02c194a3d2b81a9d826d1936426592a59264c77bf25ec376625686671225dd91d213dbb8220491d4d1fb38f4c1f854ce61d92ef9c1c7e718f1b2e93191ad067721a55337718da3f9418284170179aab1f16c637951620703f161fcd5d1501a791139348271147593d103e49030d876ee80aad140f09ab520b08cf9e5207f2e36f0767000f065f368905fa0b0a04b1be8d0371427d020f464e0123e26200a05756
  | 5 => 0xffef6494ff9cb3c2ff8f18e9ff35d01bff01bc74fefeff1bfeee25c4feda575afec2b06efebaa57efe61a0e5fe55376dfe15d814fe14426ffe05bda3fe0070dcfde8aef0fde07890fdc9719ffd974a8dfd631218fd2e5e1bfd102403fced2881fcd41f59fcd1f5bcfccb8578fcacc3d5fc9e2293fc859e71fc53c0e6fc4271d4fc37636afc2c0142fbfa6a83fbf5d338fbc0c749fb6c37c7fb4a10f7fb2ab443fae6d58cfaa20795fa7f8de6fa62990afa24fd44f9937a46f9661d19f95cda88f944759af9088b95f8de8158f8dd6f12f8c3eab4f87c7912f85c877bf8048ff9f7dde8f9f7c93402f7b53681f74760c5f73f0644f71d2a22f6fa76b8f6c746e4f6be1ed6f6aa0041f6924244f68b0877f676b25df672127df6658b8bf65c5221f62b9bd2f60c1005f5ce94f6f553123af50a0342f4eebb8df4e8ec08f4e0b598f4ae5bd8f413a761f4026600f3dae902f3aed620f37f133df37aa504f35da5f2f2cc21a5f2930c13f26f4abdf25b5f46f25572d0f23f2da2f239835bf237182af1bcb3b4f1b54c25f18a45faf17d7edbf1677130f137f914f1091948f0dd44bef0cc8adff0c56444f0b2dd6ff043df49f03903c0f0270f17f01ab5aaefd9cb48efbbb2c0ef8c1454ef715619ef6a3879ef5b5d00ef4c0149ef2368b6ef11baffef0ccfe0ef0342cfeef26124eeed36a3eee032e2eed9bf10eeb0c321eeac1b8fee694ffeedea82afede4d149edcea579edc2dde0edc194d1edc15505eda01d64ed9b0d77ed8c7a6ded613749ed430b7aed309384ecd4e5ddecc699edec9a63afec8a27bcec737d0cec4b24eeec254336ebadde9eeb73c073eb3d1910eb3ae1a9eb089bc0eb0209e9ea710ffeea5084adea37c2f6e9ffde14e9dd6232e9a3e7d1e9926c74e98e8506e984d089e96f3584e960194be94638c5e8f5fd6ae8f38db8e8edd6d0e8c9c9e7e8b9b04ce87585e3e8537229e807a958e765b6a3e72d8bbfe6d85758e6b14eaee696385de68eccd6e67a330ee62c3309e62934aee621a3f4e61dcfbce5ec3bc7e5dfc2b0e5dcdcf5e5b797f8e5974086e56bfef0e541d9bbe541b5e2e535e188e52641a8e4cc97ece4a4c350e49fd874e49e3a54e47dd431e42683f7e3a92156e3984acce362f031e35644eae2e0b66be2d193e2e26f6eb1e264b0b9e259b1fce1daceffe1ca7111e1ab47fce1a88cf4e18ccd7ce184e307e140478ce1030068e0f4a012e0ea0f9be0d7e0bee0bf73e7e0915107e05ae7d1e012d70be002a971dfeebd02dfd3e4dbdfcd5d29dfa31a08df8ac0abdf680d41df509408df052f9aded286dcde965744de53759ade3f9288de3c2b7fde0cb766ddfb0188ddc77c24ddc3f8ecdd9a752ddd755a5edd59fdf6dd2a061bdd1bf15bdd0707a5dce5277fdcd1fbb6dccf3e47dc4d308adc360a15dc268732dbe83b8ddbd23826dbcaf0afdba093aedb93807edb6f501fdb6b208adb5b19ccdb52a0dcdb524866db3631b1dacc752bdac97023dab73588daa4aeb3da9704a5da471987da3a6333da1a00a7da10b201da0bbdd8da06cce2d9ff5bd1d9eb1564d9a30209d98e9fcfd9636d93d96176d5d90c98e2d8caa752d8b9fb47d8a29465d8a1e467d7dc53f3d7cd3426d7b443d5d7835025d77f5188d77a6669d653ccefd618dd68d5ffeffad5fad6dbd54f82f3d54caa8fd51e9aebd5139a6dd4fcb96dd4fb7a61d4e162dbd49a29d6d462e142d3f1af58d3f0fea9d3aaaf99d36c93b3d365796dd35701ebd3503f33d345127cd2d2e6aad2c9b5e8d2bff6d7d2b866a4d2aae2e3d2734458d256addbd21a4db5d1fc1b8fd1e3bf02d1afb1ced1a374e9d18172d5d16a2f93d16393f3d1612441d15787e7d11f5d03d0d6d178d0ca289cd0c108b2d08809a1d0753fe1d01e044dcffe6b10cff5de7acfceae39cf96f0eacf82df60cf58c2a3cf3eece7cee7c997ced3a6fece59d250ce04d70fcdfe73dccdddcc7dcdc877bbcd9b5c29cd902abbcd814176cd581953cd4a6d55cc31987fcc1bbd0acbaabf4dcb69e7a7cb034c85cb021ad9cad24742cac9b202caa859a5ca5e9430ca4df8bcca46f7f3c9c05dd1c964dc48c942654cc92994ecc90068b7c8e675a9c8908805c8497df0c7b94d68c7a2d399c7a0c2dec7629a84c75461f3c746fb7cc7401d65c72773c6c6f5e7f2c6c10c23c6a65bb9c6847a86c65f3120c651157cc644f96ec63f3f9ac6377615c627db59c62492bec608fb0ec5bcc1f3c5aeb387c5a49fdfc53cd4d0c526f034c51a34d4c5006eb1c4dd48fbc4d708c2c4d1bbcdc4bac713c4b903dbc4388738c40e2a37c3f7866bc3dce6a8c3cde25dc3c74ba3c3c1dafec399f25ec37c40c1c324cc11c3203c38c2d36fccc2abcc8bc2854531c221c385c20b3f3ac1ee331ec1c62526c1b74f55c1939cc7c18d4491c17526a9c1432ef1c1102aeec10f7af0c084e057c07df3eec05df82dc021da5ebfafbc6abf7a6dabbf6fd6cbbf66ba3fbf1dbc8bbedc125fbed5ea50beb37cf9beaba99abe868ecbbe7f3381be78b728be6f0843be4d9545be3b3a88be2750b6be09a37abdda9d52bda18530bd88d6d0bd6a4ff6bd5e64f7bd5995dfbcd077cbbcb1c81bbc6c4e39bc6317abbbcf0ef9bb9a1817bb7cca51bb769b3dbb6ecae9bb6e3fa0bb498885bb3d21dabaf24e9cbae7e9c3babae05bbab62a6aba7f3083ba27ddd9ba2104dcb9d7c61cb9c51e70b9add8e8b9a5d0e1b988c22eb8c57842b8c0c773b8b2fff0b88b9ad6b8828286b861b92ab83c44c2b837d726b755e68ab73eb15db72a11d5b7260f46b71e523fb6b7925cb6885165b666c724b660b760b65ddefcb638fc0db63168f7b62dc608b5f7b61ab5dec605b587700db58576dbb5710da9b5706ac7b55532d2b52816bbb4e909e5b4e216b5b4d41ca5b4c04cc3b4b706dab4a83a5ab495ec1db476addab474f865b456bae1b45434a3b411e363b40b0718b4093165b38f735ab36fb162b337488bb3374332b2fb0974b2e3e591b2dd7d81b2bf0490b2825949b1d5f7b0b1affbd5b19a13a3b18039f5b16c82a8b138ccc0b1113bf4b100f2e9b0d27347b0caa96bb0aca2f4b0982cfdb097f6a7b085b4abb066ebb8b042e6c0b0328d8db026e3f1b02018a8b0106a22b00e5967aff89188afd0310dafbdd381afb42e55af84ef9caf5d4971af1eae4aaf19c1d4af064926aef23ff5aed54d1eaeb114bfaea3f74cae992c08ae9571e2ae8eaeedae4a37e6ae2a587cae111096adbe451dad9caf51ad6e4ccdad6e1205ad2fbe60ace0c723acd80c52acb1325aac698942ac649e23ac32702fabff415eab80720bab70797dab330d7eab196314aaf2dbbaaa8865e8aa78738faa1e6830a9a5d9cba9588b83a9110176a8fd157da894e753a88be5d1a873cef1a80d2cbfa7f68b14a7eb0d9da79cc4aca78b5314a749ee38a74380d9a74338a3a731e70ca6e65349a6b79d79a6b62607a67d66c4a6646ff7a64dcbada62b0d67a6185158a5b5109ba5afd3f3a5ab406ca5355b97a51f5ea4a4da77bda4a37541a477f4a2a45805e0a4458487a3d9ee80a3bf2365a3614e4fa35d9e5fa335ae82a2cc775da2c1dfe7a2a72114a2a4d134a2a21a24a2957462a27de344a1f658b7a19a9af8a18fcfeda17c311ea1716368a16bc413a160b2b2a1330ecba0ccc4c1a0c377ffa0ad3706a07b9e13a0233a3b9ff0f4c09feff5cc9fd220119f99efb89f9616f19f9329649f58e95b9f44e6c39f3f08169edee88d9e87cf1d9e54f6259e4f9c8a9e488c259e0544aa9e00e4b79dfdc2229d84b5069d0382a69cc678439cbcd6739c74f2219c74ea4c9c52e7299c2a551f9c0383099b9a0cf49b8d3ee09b8be4e79b8a339d9b73e1609b70b1679b44d88d9b30f6ab9b2a3f5f9b1e8bfa9b030d389af3f1069aefefd29a7785ef9a64d3689a278fc59a11e67f99fd55a999da193199a6634999a4fecd9997a311997ea2b599733718993d2513992d54609922bef299125b18990b93189905c38698d9fa3f98c71e6298b5c95698b07d4998a024169895c890985690de984fcb32983ec62b980f03cb97d785e497c37dd197b0c4ac97adbd1b978e8095975fd67e975c180a975888b497559d70974115a397280b4996dede01965f294096476caf9619386995fa62a895f41b5895dba88e95a7412d95a7096695a6f225958b28a29524dec29514dff6950e81ca950c121894a03a38946cd7e7946bf689945027e694202db893e7e73c936806639363fd8f927db715925487b0923d7347922451e49204c02791ea368091dcdee191c41dc691baaf8591629ae2915873b19140a12090e1657a90d9c33390a7f74b906f3808902fe2b78fa0e0f58f9b3d358f7b74918ed712028ec1fdd68eaf562a8e9147978e60dce18e40f2cd8e3953d58df40bd68db0f4a98d8637668d75d2908d5e02d88d531f938d267c7c8c91c6838c2446e08bfa17dc8bf078788bb6491d8ba757808b69953c8b1267bd8aeb0b3c8ab5494389fd371d89e1eb6789aec8868992589789509a418946488a89310e88892eaefb88e48f8a88e2230288dad3f18890d0c488738edd8865b4ea88546d10883380d488218045881a67358807864187eabc8687d57e618787d47f875c13ca87278ec98711ea1d8706df6386cfb9e886c4ee8486bd331386b8498786b622ae869a338f8649beea85f5b00985a9691085897ce685644a6884faa1dc84f8912184f41bb484bb18c584a0f6fa8467e98284242f8584193ee183f97b7083d0c7d5837fa99c83731d808370a3c18353715c83389a7b8314903683042c5c82f43b9782e51c7882d269f182c9a0ef81fbea0181fb722d81e0cda1817929a18134b4eb81235fdf8120f49b81153dcd81035f1980cca98880c42767807b65a28075d08e80237c387ffc171e7fd89a767f9195157f2c534d7f2060517f06b13a7ecfe12c7ea737a87e860e457e2f80d87e24c54a7e154aad7e0ee8457e06fd8b7d92754b7d82b3f37d7e30777d700c477d37e1637d27e8717d2571b77d15dd327cfecb2d7ce9b6337ce2acfc7cc43b077cbdbe6f7c758ace7c705b4d7c6009267c3688ad7c3624167be732997bd59cec7bb5ef0a7ba5e5857b8484db7b38cf167b22c5cd7b1f2d1f7b1b8e1e7aeb4d9e7ad2aa0c7a7372a37a71da847a4a756a79cb976d7994bb7779158dd478f5e19278dcce917898ab7e788f908e7866d1dd77c4a8d67785055076e2366276e0907176b83dd3766ff192764789b0761e8b32761d468576161824760a75d175f5c4c775e249bc75c0b61c75bcc3a075ac812f758fa56975837d7b757d2af67562f0e4755ae9ac7531622574af34df7417bfff73d1d1c873bb57f973b9473e73660c157322dfcc7315f4947306f2c172f7f7b972c1d8267298635d7287ec1c7274064172656021725483f272405fb97220bc9f720ed51d71f43cbb71dcdf3071d5465371c737e771badd1d71a82a887165fbee7162d55b7116dd447110c78770b6bfc8708480a76ff56b086f25e0106f23214f6ec450eb6ec438a46e909b036e62583e6e3a47e56e1e58df6deffb406d9ab5036d8a5bd06d670a936d5c677a6cfa80ba6ca8f9e16c86d56a6c65030b6c111fc86bfc3fa96bed43716bca81846b8226bf6b71c2e56b4acdd96b3e27f06b3c963d6b3737786b3640eb6b2943336aea8f226add5dc56ac5e0486aa631ae6a69808a6a3986986a2de2e76a154d7c6a01e15169f8f714699d4e596979c5216976e95769570fa1690bdad069085e0c68f81c5868f4a97c68ca4c7b68b85acf689908ec683f2d756806352567ffec5367e0ee55677447c3673576a56724087c66644b63663a3e13660694d865eb7d9965e4dac665cc4d3265b671aa65ab5b4e65a1468e6580c354657dbd29656bb8f46558a9826531d190650d5f62650a12e364ddfca26463abc864238593641aa7a5638924a762fe35f662e72345627d3c566251806d61b67a1a618c9a0f60fb168260f76c7860f61b2d60eeae7e60eca10560e90bf560b905d26062c1906039a7af600d3eda5ffc9f775ff29bd95fd4f9b15fa7f7ba5fa2d4dc5f1c893b5f12e5a05ee465ee5ee12ff65ed49e525e9adda95e8140b45e699a1a5e5d7cf85e4fe0455e4915d05e1482085df810615df3e1695dd28a185dab877b5d7b087e5d5151205cf867065cf1bdfb5cede5345cb3a96a5cb0b15d5c5b6b205c5109a75c4e2c895c4b11ed5c3601f45c2b73e75be707775bd445bd5bd3a29e5bc43f235bb08c9d5ba5a3575ba05a685b88c9965b6078335b58f98e5b0c83c65b0ac4555afec3a95ad78dc45ad2f6aa5a42dcdc59de82f859b633d4598696655967465e59611a75594fe32d592456515914f29359027a4158f88dc058ed666e58e2e10458c4e96e58b609e858adfa4a5861cbe2584af48f584246285817c5be5809efbc5802309357f36acf57e0454b57cf543257bca1ab57a9d94e5798f66b5790b7d8577ffe90573a7eaa5704bfe45700951a56ca903e567fd21d566c1e19565d91c9560d979955ed96d355c3e73c55ae5f21552ff93454e64ed854e3063554cc8c6654711bd854485c8f540bd3ec538c7a505388c19e537eb6df53519426534e4b8b53312f0953250bde5300bad452e67ac052e3813152aa2c1352a92ff45282e405527cad05526c903452668d9d52602d8f51a7f6295115d9c051069f7550c1cf1f50acc3fe505d1b0950168aa54ffd40634ff2ef6a4fe7c3b34fdd4edd4fd585584fd539b04fa842ee4f8f32ff4f38dee04f34ad244f1bec094f196c564ee4fbbd4ebf5f434ebd55944e8adfe74e4599a94e0c78e94dffc58e4dc7064b4da59f1e4d7edc4d4d7af5eb4d7937124d500dd84d1520194d1249a74cf0073a4cdd8ee84c5c850c4c3bbe9b4bffa31d4bc3fbdc4bb274184b4759794b08c2ec4af97e7f4a8b46584a6110854a2410a34a1dc90a4987bfe94929fc9c49269c5b48ec77eb48ec147148d6373248b9305e48b8cb2e48269ad247ec44b547e9e1a547dfe33747a4694747901f8e47814dc5477cb890477ae2b1476b04bf474234db47321e29472c195e471fb07c471b919846b27afb46900a4f467d57c8467a87b84642daeb4636e4d5460db69845a1b73a45963e0f457a7c85455236664550c42d4545d31b4524177845213ff3451e47e644f094ed44dfa2c244d121c644ce4db644ae4cf04485f906447f5d0c446f153e445e72c7442233f6441017ca4404d39443f6601f43a704f5439b519043724ece42f44b8542d4b2484294b9074231e45341a9ee364182891c417010ca4157a1094155d87e413d63224132ea32412f13be412528274123a07140fd692f40d4bb1440bc61824091615a407937d9407786454071a3614068ac46404a890b40216f32400e87c940006b9c3fd8d9733fb6fe6e3fac12163f955a433f5c83d83f452d543f4254f03efbf2a83ef124c23e963b753e81ad593e70683b3e62858d3e61e6453e4b7d1a3e402edf3df563413df4c11e3da877dc3d9d8fbd3d927a663d7ea0dd3d6c9f8d3d5b23ce3d56abce3d53e5613d25064c3ce963583cd552753cc07bab3ca16d193c87bc683c5e7f7d3c4e9b503c1bf8c23bd051573b5411493b50e1363b4011003b2262653b17c29c3a97cad23a60ff403a0c903639f9bd8039c9790939c4595b39b19f22399ebbc639837049396ba3f3395ac1be39523203395227ef3944bfb3392f65a8392e79ea391b959c390dbd4d38fde6eb38d66e6e38b0f551388d8c373888876b38840a19384ae5663815d97737d7150837a22c5c373c058a370ad2523707be3836d4749a36d0388236cf602c36cdcda3368632f4367a0f72360ea09835e5441e355d9dc33537db12352043e134faa76234f9d78d3473a7053423cc0433e06ca433d4a7e033cb4b0e33be919f339a60033391b73f32f83ac532de492f32d0cde73243cfa531f4330b31d4e5f931cebf9931b00b0d31ab74913181f0d231798b32315cd603315844e53143cdbb313ad3ef311181c0310dfc9730a4bb6c309a5d743087572c3057782e3034ac2f3002d7532fce8a012fbd2e642faf8b162fa960642fa8ec322f880f532f4295712f2d14962f1cb0bc2f122ce12ee81e412ee2254f2ecf4ca32ecdaf2f2ec47aea2eb3ba242eb071742ea541d72e7df52d2e724c712e592e332e262ea62e22f9612e0e8e0b2e03d4982ded30cc2de8130e2de42c862de1d78f2db1f55c2d99be7e2d8477b62d5e2b762d56ef752d4cf3082d12f85a2cf38f8f2c7aef922c3d34bd2c3a9e362c23b5972c149b7e2b9bbf7a2b99e41b2b8947282b8546552b7244f22b61e20e2b4e5b152b4248d12b1f359a2afc59fb2ae21e162ac5f34e2a92b38f2a7f797d2a721f262a2dcf0d2a1784bf2a00590d2974b335293a68152936fe98293426342929f80b29023a9328ee072b28e2f60628df39ea28b59db42879368d2833c360282efcf0282cc6052802f0cc2800863627ce736a27c2393c27a13ebc279154db278e8c35278b27c6276d1bbf2755b986274cf51227450dcb273b9f4c27050ee92704d2072700405b26e3136626354be5261e59b825f0d72f25ee4f4d25bf815d2542e8fe24e7f8fd24ce451724bc31d9249de505236cefc7236518f223437ff92334e65222c0e9a9226ce529224e978f21face1c21ddd0f021d5480021c9f30521bf1b50217b53d62143012b211e8bda20e9fe3c2064e0472050922e203dfddf201074bc1fa969471f854ce61f3b642c1f2937e51f23fd4d1f0e485d1ea34da51e7de4811e04e3301dd1b0181dbd3bc71da0342c1d98f0d51ccf44281ccb47781ca2609e1c35a0e91c20c8ce1c1bf1a31c043c071b8b98ef1b622d091b5f6ae81b4a16291b2e8b111b09578c1af682f41adea3b91adaad761abc3e981a7cd8601a7adc9e1a66b01e1a61c9941a57fece1a43c29e1a2477311a190b1a1a0b77ad1a087fa019ef875b19ca6c8c19c5db6e19a9a71c19a77d6b19944919198de4b1197f18491940b7ff191679c4191458ab1901549f18a3296618a242b81820c75b17f5a5dc17df021017b02bfa17a956a3172568c11695ae64168ba07b168430a4167fc2b7166cc0d6165a4884162dd1dc1628e8a7160dd82b15fd935515c22e421598271f15966bf3157b186c15574b9614b18d4c148247f814308c0f141cd713141807ed1409560313f2e6dc13e2025413948f401376477412c73bf8126def961250913f124f9f13122a80b212174b7711edd5a911a4952111a1bcbd11a02ad21164fdfa11508c8f1138e3041125e3c21118d09210c680eb10a159e9106e1cbf103e4903102de529102744fd1001fa560fe3bd9a0fba8b9b0fad45d30f8146ab0f21c0120f00a8f70efe16250ed9ca410e6da8030dcefe7a0d9700cb0d06c5f20cf62a7e0c99935e0c9160d50c86bb830c3f8a330c306a070c136c4b0bab4e150b6b347c0b64472c0b3711730b2c138a0b14591e0ade23870a9ab0c60a47d57d0a3f95ff0a31ae5f0a2e4a880a01768309bedfa9099fba50096fe99a096b741408fd57f608efd8fd08ed2b3008dfa7d708cc2dca08ca6290087e0b45087621ca084c7e9a084546eb082327cd081fa42f07cb5a8e0796ce6e07500266074ac19a06c9e22906c7ec9f06a680350639f72a062e057505c86dfa057e69150555475c0553fe4d0541afe80541acb1052d76f304ce8e4804c67eaa0461caa10432417803d255fb03cfc39203b7acb2039aa92e03827bcd0363b28d030c0289030629ef02beef71028972410277282d024af07a0248633001d1f70a0155c872014b47d101487d9401173a0500fed33800f3c33e0098adff004c9899004c19c8002c808b
  | 6 => 0xffdf0605ffbd33a6ffb35efaff5ddc44ff433943ff411332ff25971bfef89524feea909afeda575afec9f380feb4f8e0fea88b96fea61be4fe94c6d8fe74c612fe42bfbdfe358e60fe350358fe31cd60fe1e10e3fe1b7541fe060055fdfe6249fdd1de1efdba3784fd6d7e17fd651f72fd48adcbfd232782fcf57ef4fc640b6bfc490470fc3e3ac7fc206f65fc0446d4fc014ec7fc004583fbd217aafba82c3cfba1a711fb9ec9f3fb9baf57fb975e10fb869f5efb7c1151fb37a4e1fb2ab443fb244008fb14dc8dfb08bd35fb05e4d1fb03dc44facc785efa96e3b5fa5d2130fa3a8563fa239414f9b53546f9937a46f9926eaef95ec573f93d0b61f92f2062f9277823f91ffe83f91eb3aff9038be9f8ed7897f8d8f3eff8d733cff8d5edc4f8c3e98ff8b0da1df874f3bbf8658ffdf862437ef85cb497f85317abf8492b2af83e03d8f8337e6ef806a752f7fe97b4f7bbdc63f792e392f77c4204f77bb62ef7686328f75a8d26f7440839f71d2a22f6fa76b8f6ef4f4cf6ecba56f6ea86b0f6e15542f6a3fbdcf686f4cdf67a781df64e358af6469f81f63f53e0f61fa967f60a090bf5d06f87f5bcbb83f5a9b108f52d337af50eaab5f4851508f453471df44e4bc8f444d1a0f4413c90f43b1cbcf41d29d0f3baf22bf391d84af38ff22bf37aa504f3656f75f34acc74f3321d15f32d2a4cf319d349f3002855f2d95f08f2a23190f29ee8f5f275a948f26b163bf2396091f237182af219959ef1ffbeb6f1fac97df1f30e44f1d3816ff1c1cab5f1bd2d9ef1b5ad93f1a810e0f17d7edbf16cb2a3f12abab3f121de4bf103b816f0d33919f0d00915f0a981bbf09446c5f069c3b4f066772af05a6959f04615cff02f6952f00bda05effd6168efda2315efc9c9e2efb39bbbefa65d24ef9ce9aeef8e328fef67280fef38611def2c7658ef2bd339ef25d71aef11baffef0ccfe0eefdd3f2eef88b03eee352adeee0fa31eedfd069eeb12a29ee9317b7ee897c4aee62f4f0ee552291ee359927ee2fbe5fee2f85e3ee2b2745ee0df2feedee4955ede194f4eddd5d4dedc194d1ed9b0d77ed963713ed66d201ed5d1653ed1bd4c6ed054e5aecdec700ecc9d47cecbf76f9ecb94b10eca813c8ec974709ec7c86ecec50be5bec459709ec457c5dec40a4a4ec2e2c52ec1d1a09ec0e3a83ebf2a50aebb9fc7debad2276eb967db3eb5a612eeb3d1910eb3875e6eb2784cdeb14d246eb149946eb031182ead82f2bead3133ceaaf4799ea5cf07fea156f6ee9f02404e9dbe3c2e9c76479e9b1adefe98e8506e974ae0de945c76ee8f5fd6ae8f38db8e8e329dee8d85d53e8d1fe95e88829cfe87a9a06e87739c5e8537229e83cb1dbe826d49ce809cdc8e807a958e7c94c73e7a08d2ae74cd709e73a7f0fe73080a1e71cbdbfe70a1613e6e4aaebe6e0f239e6e0bcf8e6d6e77ae6cd55fae6704de6e658eb6fe6061f4de6031865e6025caee5ec3bc7e5e0a7b9e5db14a0e5d4dda0e5d09279e5cdf532e5cb2522e5c4c0cfe5937855e5813c65e55e5402e4e5aebce4cb19efe4a2d3d0e4a16197e4967085e46ee550e46e0a5be4413257e41eeb20e419ffbae404f499e3feea5ae3b54ba4e3af1031e36ebb40e33ff44ee3357f78e32d6a4be3007389e2f7a25fe2ebeefae2e7639ae2c2ec38e2910f7be244e8efe23c0d89e2254fb2e2178fdee19dca44e194ec8ce18281bde164a984e157f629e0fa8ba0e0d70ce8e0d32686e0c0ae34e0ab88dee0a83e73e0a675e8e083879ce07fb128e07c402ee0743ddbe0429d74dfc823afdfc240cbdfba7690dfb949b0dfb4b5a7df93ef36df510906df312c0ddef4f378deee03a7dee5f7added286dcde9f8a14de95cabede51af1adddfc87addc105a5ddb94120dd9c1a84dd53510add4600abdd455e88dce317d0dccf3e47dcabc138dc75a3b6dc56d3d3dc4d308adc44450cdc30ad7cdc2e67cddc1160f9dc10fbc9dc000925dbda6985dbd859d2dbcaf0afdbc1473edbb3d6c4dba093aedb9f38badb6f501fdb421240dafc99e2dad4e92bdad3134cdab73588daa4aeb3da820d23da73c233da739fb7da72ffcfda686006da45a383da3f4640da0ec244d9eb32f7d9e8683cd9e83aead9d58863d99b0b86d965e733d95d2da0d94a5aead91a1673d914f6c5d9023c8cd901dd4ed8ee6eaad8d40db3d8d2ad20d8ab5f28d8aa6701d8a2cf6dd8a29465d89e03b6d89cffdbd8955d1dd87f1754d87c4813d879708ed86c3306d85e5ab7d84e8455d84d05abd848c588d8445da3d837d35dd82d04e5d8067d8bd80192bbd7edcd33d7de29a1d7d924d5d7d78da7d7d4a783d7b6a362d7b443d5d74e90bad725bcead6da89aed695bd4ad68ca2f4d6585ba2d64c7c20d6305066d62ce2e3d6251204d620d5ecd61ffd96d618841ad5ed9375d5d6d05ed5caacdcd5896b4fd55f3e02d4fcb96dd4d7e88cd4d04ab7d4bc1b17d4ae3b2dd4ae0919d49593bdd47bd10cd470e14bd469f010d462e142d45599cad44a74f7d3e7643bd3e09ad7d3d2518cd3c9d3fcd3a2b9a6d374696ed3589c37d3310a0ed32edd33d325454ad30f2f09d2e8f8a2d2e31462d2e254a9d2b4b473d26782c1d2542343d248d82fd1a3adb5d1946d0fd1741b36d16a2f93d15787e7d144d075d1258363d11f5d03d1078ebdd100a877d0fc11fbd0f5c058d0eaab01d0d28e3cd0ca289cd0c7a6d1d0a8e24fd0946b25d07d36e7d0621f2ad04193f3d03f33a0d01e044dd018ac46d006745dcff44afecfeafadecfe1b5a0cfd7f496cfceae39cfb6b018cfa81598cfa6cbebcf854999cf747c96cf3b505acf2646d8cf1f276bcf002880cef9899ccea911d1ce95f194ce9332dbce7a9300ce78066ece6ff337ce62ca4bce4d634dce38bbabce1fea0dce151854ce04578ece010edecdb92fdbcda9cb9dcd76cc10cd7396cbcd6ea915cd64c0d1cd4830fecd38b078cd14d86acd09cfbdcd0292c6ccfc72e5ccea5be8ccdfcc7bccdba0e4ccd51520ccc3d48eccaa629eccaa588acca78cdfcc9cf04ecc879643cc65ede8cc6395c4cc0925eccbe0b806cbdc3ab4cb81c775cb745301cb6e0a12cb6538e8cb440276caec5ce4caea8185cad9e492cad5e3bfcac9b202cac2e25ccab27f78ca9ef87fca92e63bca6fd304ca5feed3ca4c8598ca32bb80ca2790c7ca25fe3ec9d2400dc9d016e7c9c2bc90c9adf1e6c9682229c966d133c942654cc8c5509fc8b033fdc8879c02c852d7fdc8520828c83ea495c834e775c82fd754c80bdc44c7feb13ac7c9d3f7c7c48d34c7b94d68c7a0c2dec795779cc77f9a5ac7538e36c7289b94c71f10d4c6f2909ec6f1dc26c6eb5aecc6e9e7dac6df299fc6dbc530c69d927cc68c3cb6c67bfeb8c655ac53c6556f71c6506b60c64f85dcc64abb29c64a56f2c627db59c60fc150c60dc0bfc5f574ecc5e51bb9c5bcc1f3c592a092c56ef722c5216b32c5101ec7c4da216dc4b5069ec49bfe56c469b25bc4389667c41ee281c40ccf43c3fcec07c3f28e0fc3ee826fc3dce6a8c3afa8c9c38cdccac37dff6fc37a6478c320a031c3155effc3011ccdc2fcaf6bc2e03feec2cdc79cc2abcc8bc29ac60cc292a6ecc2854531c2815743c274e157c260dd44c2281e7ac2277d3ec225dfcac1fd7272c1bd8293c1b1cf8ac17b29fcc166bea6c14043a9c13a082ac11a906fc10a25f7c0f1ef19c0dca851c0af2010c0939e95c06f2944c06b28f5c02bd512c0233b93c00c3bd5bfb57db1bfa12f98bf935373bf3e4c4cbf1dbc8bbf194836befa06b1bef3f015bef214b6bee177c3bedd76f0bed5ea50beba12a9bea68bb0be9ded8fbe95076abe776635be749ab7be3a4eb1bdf3eb0fbdce81ebbda92ceebd85ffa8bd5889a8bd55809abd0ed7b2bd048c59bcf0d196bcf05939bce98e3fbce38704bccce3d0bcb1c81bbc8f2f33bc8c56cfbc75796ebc376a85bc1fe192bc1be4e2bc15b172bbd16728bb872d8bbb863e53bb6043a8bb4d2b5fbb26a405bb0ef6b6bae1271bbac54c5abab2ca73baadea21baaa1943baa525adba9ab393ba7f287bba5d02a2ba5870f6ba3b4401ba2b4ae0ba2530cbba0cdc02b9d967fab9b74d88b9b266feb988c22eb9768a53b969a884b94024c5b91678d8b8f81ad5b8e4e683b8cfb5b3b8c57842b8915569b8892995b8732c54b867172eb864f615b8575f60b851f209b82675b2b8146274b7f3c6d0b7f2e022b7f0fa31b7d7c644b7bdfa69b700c964b6f9f40db6f4d742b6bd498db6bb5495b69bb094b68d16edb676062bb64546dab6191a44b5e64bceb5d5c867b5d4ce0eb5d06021b5bc4c5fb5a51d0cb5874070b57e6f46b5798611b552feb7b54e30bfb54c7de4b52d789bb512cbacb4e7095db4d38471b4cbb5d6b49b31c6b476bc75b41dd056b40a424fb4055730b3fb1a51b3eb766bb3e132c2b3d2e562b3bd10e2b3a8c2c9b3962e7ab368a557b359f36db3438446b2e52caab2c6e4deb2a1848db29394c7b2825949b27e3ea3b1fc9c76b1d6151cb1b52f00b1a12ea9b1a03c7db17b1e1cb16c82a8b167e8e1b157ac70b13e7313b138ccc0b1156c62b1034663b0f864c7b0f5328bb0b59b64b0a4457eb0982cfdb089806eb04dfc1db045d513b042e6c0b035a060b0328d8db02a141bb02774c3b0237813b00e2846af78f969af77e267af345b04af2bbc98af0b2905aefde33daef23ff5aeba5da4aeb97a5faeb851b2aeb534b4aea246c4ae945f90ae870c56ae685782ae618827ae490b4dae4856bcae2a67abae2a587cae1eef2cae091f0aadd30d39adc8df27ad873795ad7ca7ccad725250ad6e1205ad6c35bcad63a848ad4bf979ad47b7f6ad410ec1ad229d27ad1f9be4acffae06acec79b4acd748e4acbf98e0ac9fffa3ac88f42aac7a1efeac59853aac21d86dabff415eabfb5a01abfa7353abe1fe3fab810771ab78f7f6ab753b91ab4dd677ab01873eaafbeb7faad76ceeaacf926faabbd1e6aa7cb0f4aa745307aa64f688aa3cf0bcaa02b612a9dc613fa9ac89d1a9860277a9811942a97ee7f2a96608c6a960a79ea91a5edda90f7d13a8f057baa8d34907a8c08704a8bc117ea8b3afcaa8af7c31a8304541a7c6bf34a78f6d0da788bcaaa761869ea74b1777a737e29aa69b5f04a66e8825a66bafc1a65a8577a650a0e3a6349fe4a621c634a61a7f93a5f71d9fa5c62031a5a7cfaea582b14da56f7c12a5460644a4fcc5bca4f9ed58a4f85b6da4f7c7d3a4bd2e95a4a49bb7a4924a1ba4847e9fa47e145da41f2bb2a41eb186a4171c14a3b2680ba382dee2a37f7598a36382d5a35a2af1a31d7f5ea312bc36a3084a1ca2d97746a2d31937a2b44ff7a2a4d134a256c759a231fadca1c5d89ea1a06cdba14db66fa145b7daa1229474a106031fa0c377ffa0a665dca09be53ba067d76fa051804fa0233a3b9ff1c3f99fdeec1e9fcd39fa9fafbcd89f99efb89f4002039f037eb09eed51319eecbacf9edfb6589ec365179ebc77c79e4f9c8a9e488c259e134ddd9db23e549d9b1bb59d89defa9d867b239d5dc4539d510e4b9d394c5f9d3115ff9d1710449caccb259c9b70a49c7efb8a9c6ad7b39c60c1729c5588919c4ae5bf9c4809989c47edb29c245e659c22932b9c1c22e79c1437ca9bd63be09bce52659bbf80669b8be4e79b8800d99b7c9eb19b7b58689b77d4ca9b76c1ec9b4d3e2d9b344d459b1e51ca9b1423ee9b030d389adccf1b9a7b51b29a7785ef9a201d3a99fff98a99feb0d099f540bd99f2a50499d02b5599cdaaff9986361099759ab39974923b99209e95990de2cc990b93189905c38698c71e6298b6ba8898b5c95698ad77f798ac2ee89899e0839899b6969899b0279895c8909895130998819fb6987c2f1b98592904985690de984d463d98497d0f982f1ec79826bee397f999fb97d3308d97b9fb3c978e8095978a72139760ee5497552d68973bd38597223cd0970fdd4d9705d3f096f07f429697fe34968fa3b3966dc7919662b6e3965e5a8a96500f379617200c9613a9b1960d0f8395e2dfb395e1a2dc95dba5e695aea54a95670cd5952d2f699524dec2952192f3951f326595168b9d94c7358994b93f6694adf90d94a3afa994a0ae2f947d8b2d946f6aa0945027e6944bf3d9943f58fc9439897793fef94793f0de9a93a44a63936444d09353036f932b867193024bf392cfb0ac92cb427392b2a1f9928e00bb927db7159244a92692416868921ae10e91e3a98291dcdee191ad680d91abfcb5918fcb11918a20ca917abcfc916c730f91687d369140df909121a23f9118426d910d512390dae36990ce1c4a90b80e9f90ad161590a7f74b90868ebb906f3808902de22d901601b39004f4758ff653338fdf568f8fc239528fabf1868f89a12f8f6b53198f3f7f438f18f7e98f15fc1a8f1323b68f0c502f8f01aff78edcb1c38ec1f3888ea241978e9992728e85d95a8e82e4e38e78d9a78e62586e8e5d6d4f8e42fe938e3f062c8e3dd4128e3aec9c8e30d0518e0160908dfcb8fe8dbac9aa8db0f4a98da3b53e8d7d2de48d531f938d356eb88d2bf2948d1f42e88d1232408d11f2748cebaae68cbe4db98c9ca63a8c9b5ae98c994a2e8c93a8e98c87438f8c8130f38c6b3af78c1153ce8bdac52b8bc41a7b8bb4b81b8b9bc25d8b99a7348b7f978a8b75e0a58b5cc0998b2062a98afea5458afe7c0d8ac45de28ab549438a9f91658a8db67f8a8b7f188a59392f8a52a7588a302da28a164f768a0230e189e3391789cee2fd89bdbc2b89a1221c8988606589507b838926c5968923f72f88df227588d56df888b0b6ba886d7387886233e28846ec2d88469ad9881a67568817ee4d88068c7887c6235287a40f988787d47f87811dfa875a96a0870706c086b8498786b6541286694df486674ff18611c40d8601ec1d85e6d5cc85de784285da174085c77b5d85ada37085975e42857cd0788579d21d8552f0f985403e728530601f852d7a64851563848514e454850d7cc58508356784ed518984e2769a84d5af7b84bfa1d084bc9c5f8487d142845417eb8424bb7f83e6fe2283a7b65283a2896c8372e64a8371339a83461c95833e414a831490368313e360830a8b6283042c5c82e8e83b82e444f482dcb5ab82c9a0ef82c2691982b38da0828b87da826bee9d826500808231efb0823153da822231518214a56281c1809e81c00c2081412a8b813d01e9812b6c6e812913ab8126d619811b0e808119c571811985a580fbe56b80f84e0480ef363f80e4ab0d80c3fe978090e4fb8066c6f080453d81803db37c80287e2d801011568008dfb6800049cc7ffc171e7fe2585c7fe1ee767fc7dba87f7d73d67f4665c77f3fd0a77f2c96987f24824a7f1dfa987f06b13a7edb5e1a7ecbf1137ea131777e9549b07e9312497e81497e7e60cc607e55cd097e4ec3927e23244b7dd4a35e7dbdff927da413097d902ff77d8cc8ee7d5d54d57d14965b7ceb129c7ce6b5a67cdd01297cc766247caa9b657c7aa38a7c4bbe587bcdb6837bb5ef0a7baba2c97b9dcdf97b86a7847b8362557b7724a17b5fd9f87b5a15ee7b38d8fc7b1b8e1e7abfed8e7aabb73b7aa33e4b7aa2e5d57a86cf207a1a0d927a07d2f779e7a21479e6fd7679d263ae7997b6f6798b00a2796a9e1679576a5179446c6778f39f7878ef712678b40b0278b2144478a5179c78a4f9a2789a0a5b787e724878623dd5782e8a9d781b44c177fcf3f077f8091477f66af477f331d477690846771dd1957704e144770151f676f07b6c76cfeef776cb03d875e249bc75c79f5175b50bdd75a46a5e7590b44d75508d69754b744a7532ff9f752b14dd7509b0747503789c74e4fe1c74b8c7c374a02062746437dc7454b3b4744d56dc7432004a7421b39473e981a773b37eb1735ada1173424cc773419c187322dfcc72fb4d0872bd312272b616dc72a0dca272669955726637967265602172633f89722ab77c721a535771fb805271f4f8dd71d5465371c3e1c771aba63a71a74b4a71945c1f718b6f6071533228714cb8fe7142b0e671345c7171192d2770f7c8ae70f4125870f2a5cd70cd8afe70bacd0270b6bfc870b22e9670a8be1570a82556708236bb70276ee7701a4ac77011a6216fd8a7106fcf86be6fcbe8846fc5f69a6fa5612a6f6ea1bc6f4f087f6f467be96f2a68c66f23214f6f1f4ba86ef8c44e6ee78e596ed9d1c66ec780bf6eb5086d6eaa79066ea960126e6898146e24446d6e0f66286deffb406def35456ddf97666d9293d36d82fa0d6d5da3896d578c716d4fc5bc6d4089726d19152a6cfb32a96cebf9986ce0c82a6cd4cbda6cd1dee56cd1774a6cbb9e336ca8b6c26c9b0ac46c4944916c36920a6bfac5056bfa15076b32fbcf6b0c74756af91e636ae287606add51ba6adb80c56a98dd046a6787326a53e9f46a52b8486a1a4f716a154d7c69f8f71469e21c44699795626996aa3469953c7369710e086953077b68e5277168ce3aed68a7b39368a4db2f689908ec689302bb6874a2a2685cba3f6837131867f25a7667bb11e2679d58846702e03966f69d6466f6378766f3710866f1604d66e4316766c867ec66c60e9866bdaa0d66b337f366af328b66a4ff6266915a14662b174a6611a992661097446603138365f6f92865d517f5658fdd09658afbbb657878c86575302d655ad11a6559987d65544c2f653f32ea650d5f6264ff50f664fba58964f601a364f53d4e64afb88764927708648e9e4164778da3646ad2436427a6316422593c64193952640b648263cd708163bf071563b3058f638924a763671d56634e0f1a63411375632d84176326ded96323c5596312786d62ea8fcd62db100062ccde3062a2956662971d876279b5ed62756980623ffa3762240d3b61d3547761b67a1a61b202f0617260f4615d07af613ed08d6116c2956109b1ca6107ecc460e8778260e43a3660dde20060bdb4c66060c85d5fce915d5f89c91f5f7277cd5f700d3f5f5d5ab85f24de355f0059d95e88c55e5e79a9385e6e59fa5e5b7d255e2cafce5e21e2a25dfe4ad65dfc47095dc954975dae50a65d9f28935d9e32b45d9c6fd15d9399ce5d8e4fe05d8bd7f75d77ee255d45f2645d40cb2b5d2b3ac15d196f535d188e715cfc27a95cd9743f5cbd0ce85cbaed655cb3a96a5cb0b15d5caf02665c9a95ec5c8707e55c5899575c2d15e45c0a106e5bf569175bbceba85bb3b51a5b922ad25b117e085afb04395ae1527e5abf68585abedd0f5abacb245aa323195a9a25f45a984e055a7fa4665a4e18925a42ec0b5a193cc35a06c7d95984ba1c598305a159800bf959787b48595993215948af365928638b5915bbdf5914f2935906e42759027a4158fe765758fcd07f58dd085f58d95f9d58d81d4058b609e858a6d9b158874074587265745835799b582f3962581615b15812f7b3581164e258039d5f57eebf1a57dc3845578ce23157665ad7575c7c62573517485729d91f572612fd571f7c43571a0b9e56d5663156a683f9568f4ecc567cfcb156786cd8562ba06c5624318d56082fcb5603fd2b55da1df755b7649355b154cf5589997c557f059a5567bf58554853895547e86f554663be552ff934551254c15508667054f0b88654ebcd6754e64ed854e5753154d80d7c54d6144a54d5eafe5478b42a54685b8e5467ab905432b4245424ba145410ea3253f8d7c953d6248e53c74b4953b628cd53a7585053a4d21253a092585359d2665359ced45307ed0a52e67ac052e010c952c04ed152b28b9b52aa2c1352a97bf95287e5fa523442ff522e1af0521ebf89520fa1ff520bad9951c738e351b16aa651a5c5e5519a6ad4517f81565161d41a5132cdf25126951f511c16975115d9c05100994450d86fdc50d0d76450c045d050bd201750b1c67f50896a2f5028a86b501b46da4ff683ec4fe8ca6c4fdd4edd4fd6521a4fa842ee4f93842f4f832afc4f70b6174f6d828d4f6107914f5ef6d64f492ef74f36b18b4f20ce7c4f0e70f04ed58d0b4ed4faf14ec6fb894ec04b794eade6e04ea1b9254e8f11794e7106964e6f4bb94e56e6954e4a7f3c4e326fb04e0c78e94e01b22e4df494bb4de9c9774de6a6df4de60f514d9ad5554d87adac4d800e794d7af5eb4d61ae054d0ee28c4d0637cb4d0609884cf0073a4ced4cc04ce0f2ce4cbeea3c4cbeaf744cac03cb4c805bcf4c18f8134bdab3264bcb394e4b9475624b9007c64b4fdecd4ac116ec4a96e1fd4a0fc2fc49e0820549d9035749bef7c449912cad494fe6ba48dfa0ad48dda77b48d6373248ad63724880475b48413a8548348315482c4d4548187d6348013b9447e9e1a547c46c6047b4085e47ac654347a6c137478f1474476337b8475e02bd47472883473bab0c47347efe46e7a3fa46c40fec4693d612468f792b467a87b84679eede46533a144642daeb46187dea4617353045e73a5b45da89e945ce043345963e0f457baad64568eec7453a9d7f452e285045082c754505ae0a44f5239d44f49e6e44f0d6fa44f094ed44eb3aa244d86a9544c4b34844b184634490fd604485f906448282e8446252054459238944371ec34422da0b43ff388a43f412b043c8687c43bf1c5843a8a34f43a704f5439b1760439621f6439174f24378494843689ac2435f64eb434ee907432a8bef432861ad43160421430fc0d442f44b8542dd203c42d4b24842bbb05542b57a1142ae3bce42a6e73c429d664442887e6a42864bf14276deea426de1c5424a7095422c2e11421d14cc41f7be8341f56ea341f2b79341f15ca841eda28241e6df8d41e611d141a9ee3641a268864182891c417f913541694136414e4da64146f626411675bd4114703a40eb386740e06d5c40ccce8d40c67d6d40c642a540c200d740bc618240b1502140ae765a4096330f4087ef004083ac3a4071a3614038f7c3401d6230400b643e400962fa3ffdd4753fe3561d3f955a433f73d7aa3f22bd803eea8d273ee98cc43ee6b4603ee3c6d33ecc42c53ec8aa1d3ec806cd3e8fa5853e8d42c73e8191ec3e7193b43e2f85fc3d9929943d8817de3d85971d3d5182263d4e5f913d47fb3e3cff833e3cd552753c55461d3c21fb3b3c0d73e23bf144ca3bed17f33be70c1e3bc58f903bbd81333b5420783b357cf33b22d5473adddc4f3ac1f09d3ac14ed63aa5087f3a9b69433a83adf83a7adcce3a6f29693a41dec93a3e83e93a18497839e951ad39c8235e39b570d73999fb9939782d34397081f8396283ee394df318390dbd4d390d413b3903710c38e7e3f338c3d487387df1cf385660f5380666c537fba5e137f0c18537e665ff37d0254237a72e4d37a068a1378f639a375de771373d77963736856e37321f203728235337141b4036fe5a8a36df1e0436cdcda336c04bc036b4667c36a9262336a63adf3678a8b8362f7b70360f649435ff51b435fd01d435fa4ac435eda50235d613e435af471835adabc035980a1e352c45fd34f7de9c34f7a6d534f78f9434f2cb9834e8008d34d461be3494ff6234757c3134657d653424f561341ba89f33f0d7a733d3ceb333bd755633bc93f833b1a23c33a0c555337b6adb333884ab332a50b13311e15e330db2ac32ee479132c54caf32b49afe32b119fb329738b63237192d31f4330b31dfffbd31ce548431cc111731ad26c531ab749131a6b85331a0bcc5318e10b63181f0d23174ef53316e20f9316c103e315cd603312d7c503114bb35311181c030fca45530a8af893034ac2f303202e9301d7d0d2ff894ba2ff328b92fbfd5772fb9e2db2f880f532f8285bf2f8080262f4295712f2162d32f0dd4cc2ee415872ee2643d2ecc12002ec8e2072ea8f7592ea40c3a2e85680c2e7056522e5b3dd82e4820722e27af712dfc552d2dcfb68f2dbd04082db17a502d984aef2d91903c2d89f1442d7fc0652d7a70522d7761f92d6a171f2d5586492d44a9452d3249d12d0192182cfe93e92cfd2f6d2cd6d3552ccb67b82c8585002c63c3b82c29c9872c1f4f022c0ca36f2c08ade92c06d8e02bedf9302be263f22b9fe5be2b9bbf7a2b96f6cb2b67346b2b61e20e2b4d0e6b2b3905002b2fb6842b2da6982b2b3ea72b1bae712b06e68c2ad4556a2aba32ab2ab8071e2ab448aa2aadce102aa59b972a87c88a2a803be92a63052c2a5130d22a00590d29bbe42f29b759e029529348294dd48c2936fe98293426342933d92e2925c16028ff65f528ff3a0628ff22c528e2f6062896e5f9288d39c4288aca12287f4c6a287d0f62282b716027eaae8327c42c4c27c4272927b6525927a50a7f27785e58275823b0274cf512274017dc2701b7d626d871ee26bc2e2f26af016a26acb1392662878c26577cd22620575726158bf32608e6f62606c01d25a7889c25a33376257c8284255cf0c72512e02524fa067f24bacb8224b4e7d72498d1c0248c586d247beab52444b9232431f3d3240bb634240027eb23e9285723c768a823b886f123540f8e2321654422f36dd522e798622290c5a22244d9062235b9e7222f42a222230760221a3e5e21b9825521b90d8121a938ad217a0190214c3c76214c0f9c213d920621316b102109254920ab5033207ead1c2073fd4e2065db3c2053fc881fe9f7231fde378b1fdc5ac61fc66dfd1f7419a71f67bfb51f50c43b1f4cb48d1f2937e51f0e79bd1e69c3361e574ea91e433bdc1e207e9b1e0d79e31dfb01911dd6abb41dae91381d801e471d7562b91d5f85b41d5ac3cd1d579afa1cd351621ccecde61cc0a9b61c9e792a1c5d5bdc1c4f689c1c3cc02a1c3a53a21c38410d1c14d8761c0e5bde1bececca1be901641be46ce41bbde58a1bb0a6951b87261c1b8015b71b79b0e51b622d091b4a16291b42ed261b37d0081b1017391b068c791ae0051f1aa7f5d41a8fc4f21a896c851a7fbf691a6fca8e1a6a1abd1a637a5d1a4e71e21a46ffc21a27ea881a23477b1a107a271a0e534e19fddaed19f2642f19c277f319bba04719aab7ad199b12d9196a3ade194de0a918e558e618c36e7918b8b81b186156d01852d27c184c4c5418467f01183a96ca1839d0bf182d6c001813496517f5a5dc17e02dfd17df021017c01a2217b76f4c17af0f8117a2b36317716f811751ac10174b802f17395f651728f8751717ca471715464516d7da3c16d5a2bf16cb4e2016c9c83116c8d46116aba1fc16772a84166cc0d6165c5cfc164c6c3716431caa163d4d181632d3d1162a9a911621e447160e61101608db4215fea7f415cd522215ca8ebe1598271f157b186c156f28a1153bc6dd1538fe4114fd1e9e14dbc41714d15a4114d13d7c14cdc86514c60a2714b38e5314ab871b1493f5c7148ce58b1479253b145b8fb91424da28141269a2140f913e1409560313fa1d9c13d3964213ce012e13685d6e134d0f8c133e20f9130bf5681309e4ad1305003912e9c5b512b6a984125ee1da125c685412579030124362031228601c11e900cc11e88e8a11de3ee511b5fd901190fd281187b178117cf5ea11715a0e116d7b4d1125e3c21117d556110b7a8c11016bed10eec44110eaa5eb10dd42741080191110677ab31056fbcd10075d370fb540a70f65ea930f4f42a00f3f63390f0e1faa0ed9ca410e73bebe0e53423c0e2adaac0e14d6130de49bc10ddf80dd0dcebe820da6c19a0d8ae5540d6ef64e0d23c80d0cecec170ce268f50ccfb8530cb7a8020c701e940c6dbe740bb5a07a0b730f080b61bd370b3de0e00b3b623b0ae87e3b0adf7bef0add35f00a9b6b480a8d33ac0a8aa9250a60ee5c0a3b2c910a3a67020965eaeb09653d180962a67109527ec0093a7a5c092d33350918e6bc0914f44008edebc808e7d60908dbae1b08d9a1a608ca629008c786c608bb218408b31a4c089f8c450883cebb085c783f0858fb7b0848b9c7084546eb0813d9850808f83e07ecd2d507e9a65b07cd3998078fcae4078cb38b076ff09f075089c20737ff3807318bc40713889906c4e53206be3cb506a27586067b106c0674a5eb065f23610650285906258133061da19b060237c205f093fd05ef94ff05e01cbc05cc36e105bf17b305bd90c1059890590578ed3f056a2ab10553fe4d054c6d5b05350fd0052d76f3051f6887051ceaa104fbf8bd04f1e3fd04c4493004bf5e1104bc566304bb05fb04a946f1048de1930482e87504826eff046f0de4045ab0520442d34f043020c8042e9a11042789ac040ef06803efd31903dcb14703b7acb203b449370381094b03742302036b45140353af74034d9ba8032e94a5030629ef02e3406202d110e6028116b6026115f0024ed3650237c0b4021c818b02066ad101e8cba301ba88de01a21ddc016ae26e0159cdf501173a050107178900f2e5a300efa74100e20abf005683760052b15a004c19c8004bb3f1004809e70046b89c003f4bed003d3e74003bb5ee0032b6a00009a34100012a81
  | 7 => 0xfe8b2c6afe3ab7fbfdac1a8ffd72800cfd6d7e17fcefc5fdfc916895fc65023afc4cc513fc266b88fc014ec7fbeb3356fbb4eadafae2c83cfa4ba1a3fa3c6202fa209887fa0b688ef969da2df8d55786f8d0a963f8b301b5f8658ffdf8578191f85317abf84e323ef84d6de9f806a752f7f7771bf7e6cedcf7c302def77fd6ccf763951df73f5c84f71737b0f6994410f685b4b2f67a7689f66aa908f5cd9a1bf57c3dd6f52abb61f4970128f44155f0f43c6ad1f436129bf3b8f8f8f326c1f8f2c83ddaf2b58b53f2588a74f237182af1fac97df1e0f5f9f1d1d9d3f184e069f0f6634ff0f4a06cf0ebca69f0e6807bf0d01ec0f09446c5f0836b5cf06cb401f066772af02f6952f0290d46f00bda05ef472156eebe1ff7ee398319ee1798f3edf2568feddfaee3ed9b1ca6ed830d1aed5d1653ecd84b16ecd0abe3ec56d535ec56a6f2ec40a4a4ec319038ec0e3a83ebff0a4ceb69957deae512cce9e77f67e97c6228e9606066e90f952ee8e1ca17e8a08424e88829cfe86a855ce860970be8303e17e82e44e5e826d49ce7d0e4c5e77ceaafe7691acde75e4eb0e751d8fee73a7f0fe6fd02ade6b20301e6384164e6025caee5e01695e5cb2522e5ca8c48e5937855e576f024e567d29ae5099b41e47ec5bae46e0a5be458c9dfe42907ffe41550b2e3e19acae387bc2de3737775e3007389e2f7a25fe2ebb4cae2e2125ce2c8e6b2e2b9382ce2b00255e278ff17e266a18be244e8efe22dbda6e2254fb2e2187c14e206177be1d91bd4e1c93731e1c77c54e17ccb7be164a984e141fa12e13e3fece0fa8ba0e0f305f0e0d32686e0b9dea0e09eeb10e0671327e0171ad7e016e00fdfe6d079dfd88c6adfc240cbdee5f7adde1ce02fde194787ddd22f56dcd63487dc9898a8dc2e67cddb8cb3b0db6f501fdb421240db41e234db37a988db0e1e9dda8caf99da1c4087d9ec06add970ae85d960d966d93f6af6d8c11f62d892ce1ad85ddea5d8436b3dd838815dd7dab383d7ba82a0d7576925d74c434bd725bcead6a719a2d68e1500d68722d8d682bc8ad64c7c20d610e92ad5f596dfd5c61260d54fef1ed54d9f3ed54ae82ed53e426cd4fe492ad4a67e41d4436902d4389df7d424ff28d406a6f5d3c9d3fcd37592cbd3023fa6d2cc0845d27aee1bd241bd5fd23ee4fbd215ea19d1e7d620d1e57362d187b697d144d075d0fc11fbd0f755bdd0f15a2fd0d28e3cd0621f2ad057b3d9cff94cf3cf854999ce9332dbce72003dce1a2138ce197f71cd2053f9cd0da172ccf22c34ccd05dcfccbab489cca623b3cc65ede8cc1c0522cbd6226acb5d40d9cb57764acb3e969acaec5ce4cae79435cab6180ccab27f78ca9dabd5ca8053eeca7bdc11ca6c4bdbca25fe3ec9fe6b7ac9f63901c9d865f4c9d0d953c967952fc90777b3c8879c02c8847698c84fd770c84fc02fc7ed2ffdc7cdacccc714c493c69d927cc690b546c665e347c64abb29c60ccb99c5bcc1f3c4f3d0e0c4da216dc4cd1feec4c65194c4b5069ec469b25bc454d4f0c3cc881fc38cdccac350c555c34b5954c3180612c2e03feec2660567c23835ccc17fe00cc15485c8c10a1fbfc109aaebc09cd9e0c08e2f70c059c2b3bf3a948dbf2ed4f5bf2cf830bef81659bef3f015beb85d1fbe85d733be5f1727be2c8605bda9616dbd5889a8bc8f2f33bc8c56cfbc7df1fbbbef1694bbadf946bb42df1ebb3d8a34bb0e82f4bad0b321baa525adba9ab393ba60b4a3ba30a289b9f8933eb9bab827b97887f2b95ef0b8b90c3db1b8fb5517b7e48908b79ce9beb763e6cfb710b78cb6ffacebb67995dfb5c7c7eeb59d09a1b58dea82b57b37fbb51def8cb4cbb5d6b4899babb416a791b3ac2d23b363070cb359f36db31e9e98b2a8f4d6b29dacf6b1c1f3d1b1af7f44b193ff6db178fd86b12edc4fb106c1d3b0d84ee2b0cd9354b0982cfdafa79937af3c9d7faea246c4ae9000a3ae5ebd14ae2a67abada6a27dad9f305dad7b7816ad410ec1acf75f04acc26b79acbf98e0ac3d8981ac10e8b6ab92015aab4dd677aafae3feaa919000aa391ba5aa2dd35aaa21f8cca98b046ca96691aba8d34907a893f778a80bbeeea803b7b6a7d46c25a7524e37a6c08e09a6965194a6642603a65d30d4a60eda1fa5afc0cba5761e9da5413167a50e2e2ba4e92dc3a4c98aa9a4a49bb7a47e145da47005f1a435730fa3d385dfa3bfab4ea3782716a35f8dd2a3084a1ca2d1a6b5a2be1b2ea2a7733ba2a44cdea256c759a233ddcca231fadca157083ba13ccc5ca126ef1da067d76fa03a99909fa720e09f0dd1159de564479dc563819db91ef79d935d2c9cbe1b869c461c639c31d2419bb4a8da9b8ed8369b6c0a209b4503709ae7fb7f9ae4e4269a7b51b29a595aa49a1d15cd9975d2369917484e9905d2b598c25b4c98ac2ee8986f511e98542958983e1606981486fe9801778c97b2e0ed979b03ea978e809597885163970fdd4d970c79d296cc539d966dc791965e5a8a963b241f95b9468b959ed2f995973cf0958ff14f95670cd594fa4e77946f6aa0945f48249447d7dc93a3e48c939ee93793956f0f930b8f9a92e08f9a92cb427392b60ce4929b69e3929943d2927dc7bb9250c5c49189fe00915e30f59112682490bd5012907b58228f8006c18f5c77748f5876238ef6fa938eed871d8edecffe8e82e4e38e7c70a88e62586e8e5d6d4f8de3b5268d7bc4b48d3ee6c48d3232638cebaae68c6c72358c2f646f8bcd245b8ba15bca8b9634788b5ed7f28b4342798ab549438a8db67f8a23b0ab89d2a8bd896239ab88df22758885641a87dd45a887a40f98869d747886318fa88571c63e8557ef568556bcbc8552fa1d852bb20f85155e3e847a0eeb84364c2b842839b583ec776583c1f45483bea7ca83559208833253b582bf58af829091bd828b87da827e07ba823b834d8238010981e1acea81ad53318187b68381358ded8119c57180ee67b380e589fb80b546f3805d7efa7ffc264d7f9dacfd7f0553167e9549b07e3ea1167d6da00e7d09de8f7ce6b5a67c2a2f357baba2c97b9dcdf97b94e27b7b7f053c7b61fe687b5fd9f87b50a6947b1b8e1e7abfed8e7a92afaf7a25869a7a07d2f779446c677938d859792625d278eba8f578d96d0578b684a278234a8f77fb047077f331d477eea1257794fb1277571afa770740d17704e14476765a5975e65ab9759d198f7590b44d757d805275692189753e30e474da08be744d56dc742885fb73fea68873d470ce73cc6e7b73ba8d7f739ace14731a716b7312a73072a939a6727f7aa2724d241872399611722ab77c71dbde057137f91a70f44b2470bacd0270a82556703b48706fcdd4566faf04736fa5612a6f88de1c6f6ea1bc6f44e86d6f329a256f32530f6f1f4ba86ef8c44e6ef7695a6ec780bf6e76e4476e0f66286de68f036dda3dc36dcbd0576dcb306f6dc090a66d9e00bc6d66f2e46cb55e406c5a6d2c6c4d10546c2c3e536bfb000d6bfac5056bed8dbd6bb68b576b8535856b59c35b6b32fbcf6b3155756b2cd8236a949fe56a32ba4e6a1a4f7169b08c426988810669782e366922dd7c68b76ea2689302bb68144bb767bb11e267a2a597675c79b36738cb77672a822c66f1604d66e6150b66793903663a854965a108cf659b5898657878c8655e5e2e650d5f6264e33e01647208a1642abedc63ec9bc563ba4fca6397644063432b7e6326ded96300463862dd7a3962ce9cde62ccad3662cb01e76251ba3c61eb637b61781aad60cbc76b60c6d9b56090e118605ac36660428c88602d45c05fffbd7f5fbbc6645fb98bfa5f7c72815f5cd9445e448d845e42b2255e3215325e2e145f5e21e2a25e0ab0185df7291f5de5a4d95dc803a45da4b6385d8aec205cf9ca5d5c9a95ec5c8707e55c5f75215c5529c85c1d813f5c08649d5bdfcca25b8d18155b8807f45b56e1da5b2204975ad7cafa5ab0e1175a7741745a438b8c59fab6b259f5c31c59ada01159800bf95975ce3a5967f1f0594da58c5914f29358d95f9d58c727c258a6d9b1581615b157d9c704577713215764ffe3573517485678d0d15654e00b564574b15603fd2b55d987e354f5ba7b53ebcf3553c759e4537b6c33536e6dc5533c13da530dae5152f9603851f61e2f51cedc125126b28b50a849df5053e3d2504902364fe8ca6c4fcdaa0e4f832afc4f7812324f7415824ea55bff4e7c5a074e3957bb4e0a17ce4e05d2234df2e4334d99a8bc4d7af5eb4d6f8c9b4d197c964cbeaf744cbcd32b4c9855654c91ac304c9171954c504b754c3d17234c27e6534bd991994bcabc6d4baa22a94b7275dc4b4fdecd4b4bf7704b4b10c24b2ff6e44a5224ad49c4f076492df907492cfeae48d69fe648d1b6b1486afc4c4823e67648044d3947534af146b2240d469bb4e645f9b52d45da89e945bf259445a13e524554cd16450d5fa044f86d1d44d34ebc44c4b34844c019814496a3b34490fd60444d632b440dcc0443d51c0e43a62cbd439b1760438dd100438244bb42f44b8542d01307426359a5424a709541f56ea341df3cf641a0875c4182984b4182891c414e4da640f10a4a40c642a540a42a194056a08e4017c9803f1dd7693eea8d273e541c1f3e2f9d8e3e1402863d9929943d95215c3d04ba713cd718923c67adb33bec0e133b1eefd43a84eab43a64c15d39c8235e39b2b6173971cacd394f4e3f38c52faa385660f5384ff873380666c537fccc5737ea4d9637e665ff37d23d25379a1a7e37775c52374a376a3723cdfc370a98ab36df1e0436db0f8236b18bc33675affe36607abc36411cb135aef7f935644720355dacf2349de87a3472306233fe967c33c0080f33a0c555337b6adb3307ed7832033f6831a0bcc5316b7e7d312d7c5030f34c5530cb5a6b30917cff2fd72c2a2fbfd5772fa3165f2f880f532ee415872ea56ecd2e6699892e5b3dd82e34ffbb2dd382522dcfb68f2d582a2a2d0192182ccdcb532c7c90032c63c3b82c1f4f022c0eeb282bedf9302bed43a92bbbd8662ba576dd2b9bbf7a2b61f13d2ad034f92aad5e082a7a6d7029f02ed42933d68628bf3d75287d0f62287763052874949e281f6629281170062797899c275729e726ab340f265a7c932599990824fe9bed24e7fbb124c0add624a38e682490dbe12470730d246581c3243deef82433140924103f3f240546b5240027eb231a69f222f853c122c383b922c1d1092297afe3226480cf2259e0972234e26321f1c31221dc254921b59def21931d3c20fbe5de20ab5033208d9f582079b11a20777388206a62e0206a2314203fd3ae1ff38b891f8e50eb1f4cb48d1f32f5cb1ece11451e906e161e7893491e574ea91e1c8e821e0d79e31de5e71f1de3afb81db169cf1d9f61011d885e421c3753151c2d9e981bc5a4271b701eed1b1e53f21b068c791afc40381ae0051f1ad94e9a1aaab35d1a637a5d19c17e94186d942417b2db44169e4d35166cc0d6165c5cfc164118db15e3b87a15183cc014839d0e1454160b1409653213a551231372510313611056133a1f1613200c48129e9667125ee1da11b5fd90117b54eb1125e3c210fc43a910e4f98e1043433c10075d371002cc050fd2d42a0f6ae8360f20242d0f0e1faa0ef5fe990e73bebe0e181e2e0dfb16750d6003970d3fd2b40ce331420c4bd0180c0c3ba20bfd483c0bfd2a420b99e2000b872f790b4b62740a83993e0a5d11e409b824a10965eaeb093a7a5c0932b9b308e747a308e5d9e208a3a4ea0861e1140835c4e007f8510207ecd2d507c54011070baf51067b106c06537da80646d4f60616ac07060e477c05e1f78305bec9f505be683605bd90c10553fe4d0553b0f2052d76f304db992a04a4e99e04715dc7044c42f8040ef0680400eeb5040055f60369d6c10324192402b7bac5029eac8902777c4801c0c8b40159cdf50123f1e60107178900db2aad005a4f390029a7ea
  | 8 => 0xfd72800cfbeb3356f8d0a963f8658ffde244e8efe0d32686e016e00fd0f15a2fcd2053f9cb3e969acaec5ce4c2e03feeb1af7f44ae5ebd14a50e2e2ba47e145da35f8dd29cbe1b8698ac2ee88b5ed7f28552fa1d83bea7ca80b546f37b7f053c7a92afaf759d198f731a716b6ec780bf650d5f62642abedc63ba4fca62dd7a395e448d845bdfcca259f5c31c5914f2934fe8ca6c4df2e4334823e6764182984b37fccc5736df1e0436607abc35aef7f933c0080f2dd382521e0d79e31de5e71f1c3753151afc40380ef5fe990e181e2e0d6003970b4b627402777c48
  | 9 => 0xf8658ffd
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x7b3230000cf24000016b34100018834000024e20400019e10100036534100015433000041031300005f1030003b510100019d2030002d61010001e82040003cd3430000c134100014c1020006c533000027d2040004003010003bd34300035924300019430100018f10300039534300021f32100033e31200036c31400005234200034b34100063920400014c10300008a3410000c51020000082010001c320300034d1000001d12040002e834000063434000030430100003f30100015433100043534200000332100026424300025a2430000163340001501020005712040000ba34100005f1020002543430002052430001fc2430001ca30400018fa130002353420000243010000f430400007420300021934300005a3230001c62430002143420002133430000ba3310004fd3300000812320001063400004b510000004323200013b3400001be2030005522120000122210001bc34300015c2430001592430001ab3430001a431300014f24300008730200025534000051f2210002732030000143130001703420000603040000fe2430000f82430004163040000572100004ec30300014034300011b3430000523020001093340001023430000ff3430000272100000f234200005fa120000df3430000002120000cb3430002ef7310000772430000c33430000612430000b434200027d2020000b031300005523100009b3430002ea20400009834300003a2430003f834000003524300007832300007134100002124300006634300001a2120000513420001d334000004b3430006d02400001a020200004132300003234200003133400005024000002e34200002b31400002a3430001953410000203420001d12030003043410000c133100033534000023421400008d34000006c34100015434000030d34100005c34100027500000009620400002224000035734000036f10200018630200032b3300002df2140005712030000113120002dc1030002d61030001843200003c934100014c1000001b620300055634100032a3100001b82040004c921000043710200015073200034da0100014c7310001a623000025024100033410100007a23100009c2310002be34100025b10300033f3430001342130000743410000a621000033734100018f00000031a32100027a2040002063020001d33300005ad3340001da24000033410000055124300046810200003933100014c0000002e431000057b2030000072100002d92210003632130002be3420002dc10000056a2400002a633100019e103000117313000437b0300033933000011820400010a342000065201000437b020005073230004fb3430004f9314000334b3200002521200048b2430001381030004842430002dcb120004d93430001387210004c33430001c234100005f0000002dcb320000033410002a53400000743310000c51030001c320400046a3140000493040001a63410003341020002cd2230003df100000448341
  | 5 => 0x2cbb4000050a3420004831030005bb252000288103000344102000542a310000df1030003401010009f433000038a72400051df3100053124200001e7030000d21020006313130000be62100042262400027310300041921500023760200003631400021f35100024120500095c25000045c1010003847030005a021400059f254000620323000009612000256b3200011b7300005a37400009037300003231030002206400000a234000030ab3000003f713000340b4000060b35400060a35300035624000030a1040000a41030002dd60200047b3310001911000002fc1030001ee1010000283400007272050001253300002b324000056822400013d1010000d82030005e533400009410400042e10100008630100006870100017734100055c25100055b2530005da3530001662400001302210003623510002371010000cd330000071205000582b0100050022300026c10000054e2510000eb2410005c6353000288a320005492540005c23540002dd1030005c03540001901010005be35400006f32300001b2510001de2250002aaa400003643400002cb1020001ac3530002603310005b131500003a31000001e1000003352400001ea7040001a4340000191a400000681030002bb1030005a23140001303210005a135400005f1030007ae35000025b3500008893400000692210005f410400002a32100030f3400005923540005152240001bc3400001f310200082a1000000373010000363340001ee10000017c72000029c1030003dc1020001ea1020005853530001f31000000d52130008a7e0100012133000050624300040c34000002331200050325400001e6030000203230001e0103000177351000340b300005723340002791010006052400001d610300027310200056e31500014022300002610300018c20500001e10400000d3340004b02320003f034000035a3300002cba320002cbb41000556334000555353000344e1300013d10400006b35000018e3010000101040002612500005503530003462040001612040000df64200025610100054b35300000910400030f2400001833340000982200005413530000e73420002c635200038a10000011b6300001911030000e535000014334100029c7030000d2100000542b300002f323200038410300011b103000140351000026a12000422b020001423400008692500005f41000002371030002b5b4200017c101000273a320004ab2150003623410000223030004a62520004a525400014f34000095420400050f32400050e3520004a12340001253310000f210400049b2230003963300004263420006d46100003aeb21000941340000314204000279b430004fb35100003033000038a6240001d6b400001a0340000422a030000d21040003353400006843500003401030001d67400003231000004ea3540009af1030004e83530004e335300013b3130000f934300010121300032f1010001a86120001f31030004772510000e73520001ee1030001ce2140001e610400042e721000036214000256b430003231010004f62100000f26410001c22020001213230004ce3340004cc3540004c935400045d2540000d13300000a410400075424000000d2010005161000001d61040004c533200045522400030a1020001bf3500002ee35000010d32300030110100044f2530004bd35400044d2240004bb3540009d42030006546100004ba32400044a2540003ee7430002731010009233010004402520004b531400031935200029c70400011b1020000f730100011a1010002cba3000033234000003c642000340b420004a43540001a81040004582400001961030002e510100042723200019110100019010300049f3400002dd1010000c531200018a10100049135300041d2240000bd3230002cb10000014d35200041a2530002cb10100017c1030004102520001d6b2100006810400000961000016535000005f104000340b4100040a24300047c35400047a3240002bb1010003483420004583400002b51010001e6b020007862040000a13010000832150000be1030000a032300000f3400002172040001123200003f323500046531400037825000009930100029c1010003ec25400003f1010004593540002ae3500002881000003ae7040003df2540000633410003db2350003d9254000344f010002bb1000003dc7410002731000004443530001d67210002be21200038220300009410300006221000054210000012f2030002dd100000430354000030331000077301000344a0200006b340000034204000010a120003b32540003b025200006930100018ab430003a92540001f52050002c56320002bb60400000f350000026a3200005530100011a1040001ed35000038a6230000bea32000399224000191a3000039625400000b340000344f0200062a3500002cbb320005b42030003237200002371020000443010004043140002a020400001e20100038b2530003882210001982130003f73510003812350006c773000013f2400001ea10000015f35100037d2540002072300003ee3430000f41030000f21020000233130003732350000ff2500003712240003e635300037624200010131400036c25300036b22100003f10000003c1010003da35300044921400035f2340000f12140001653400000d11030003582530008a471200050d2150001a861400002610100016f34000034d2320000097130000be10400006932100036230100011bb410008a7f010000e83200001e37010001682310003211000000992310001e61030002112050002cba21000010101000010a320001e31010001e310000033325100032f1000007c17210003b13530003af3530001e010000008d3310003272540001d91010001d61010000a020300050f33000011335100031523100049f35000011d31200039e35200021f2300007ae3400000941010002b574200051de1000014320400054b204000302251000256b4200038e35400038d3520002fd2510000d2b210000d1b400000633210002f525400037b3530001a81000002f42530007272040002f2254000237a4000015a2030002ee25200019610100029b3400002797430002ed2530002ec2530002ea2540001911020000f2b410001212300006467400002bba210002e82530000d2b430002e7214000212313000068b010005c63400002e42240002e32530002e22510003513140002e025400027620300023770200034e35400007b32000017c1000004507300001e424300017c10200029ca210002d72140003463540002d22140003423540002cf2250002567430002cc25300043f34000015f3410002c92540000fc2100002c12510002c02210001823520002b921400003f1030000e82100000903400000e83210007403500002b02150005423400000022010004473410003223530002ac21400009e3030000e02030007c110400007731200002663200028b2150001f82030000261040000fd30400076c10000029d24500029a25400001e1010002c5b3200030d3520000ca23200060173000008c35000011b73400028c25400028b22500028a2530002872540000be221000094a400002812250002fb35300027c2510000b9210000010103000272252000068b3100026f25300035910400000910300060d2010000ab21000045d330000264254000288b3200025f25400078910300027361000040430400036c2400001133410002bb703000068b420000b122100025125100005fb4200011a1000006962230002d53530002d43530005f620400009f2150000842030000f63410001213310003ef3410001873310008d020300038a72300011b6310009211000008d82140002c43530001e36040002362530003513500000097140002b53420000f41020006c772000022f25100022c2540002ab3510002a834300018320400029f35300057f7200000632040002953530002903530000d210100021825200006322100010d2030000beb0200021425300002673000020c25300020b21400020a25400025b3040002793430002783530000be10100020622300005023200026e3520002032540000492430005282030001ee6200001fc2320000413010001f92530002663530000bd33100018a74300001e7040001f4215000013340000191b300000a410100002a2100005c434000025a3530002593530002563430003df30300054273100008c34000024f34300013db4200095f3500001d82520000941020007e835100024a3140000122100001d22510001d125300019b31200082a1020005b135000024435300010335000000c2100006442500000f464100000b210000010b120001af22100000b2120001bd2530001bb2540001a86130001b82530002bb6030000492040001013130008d02050001b525200051d72000051a73000005e3100002313530006313400000d521000016e3120001b025400022e35400003f7140001ef20200022a3530001aa2340001a925400000d2400001a225300018a10000022235200001620000019e23500019d25400021d32500019c2510006e370300009410000021a354000194254000211352000542a3000000961300005f10000018f25200020f3350000eb34100018b23500013d7430000b12100002073540008212040007896420002043540002023540001812250000a831200011824000017b25100012534000017822500003f1020005fc2050001eb3540000d422100016c2340005162030001e535300011bb2300016b25300005835200062a34000016725400002610000016325300008e21000003f61200001e1020000f2a0200015b2510001d13420001562530002512500006017200004ed3010001522530000101000001c235300014f25300007d2300000a53400000091000003237210000782100001492530001452150008373500000d27430003e435200002a221000256b2100019f35300019835400013925100003220200019233400071420500018d35300018a34300076510200012b2140003ee103000186352000128235000127254000184353000026b1300011b63400012025300017f33400058d2050000096140008a83300000db3510001192540001d6b3000003621000017635300011125100010f25300017433500010b2540001723540006391030000282300000232320001062210002f733000010025300016a3240002791000001683240000fb2530000e62040000fa2140000f52340001f02500000f122400042d1000000e53400000ec2540000e92520000e62140000e42510000e22540000e12520000f63010000092100000032100000dd2540000db22500002673200000021000095c20300014e3520000ce2540000cb2540000c42540001483430000c32540001473530000c22540000c12540001b02040000bc2530000bb23400014135300013e34300013d3430000b42530000687420004b52500000b225400013835200005f7420000ab2410000a82250000a72530000a525300013132400012f31400009f25200012e35400012d35300012c3520006ab34100008f2050001123400008b4b4200009b22300012731300082a10300002662000012435300076c10200044920400011f33400011e35300018232100009625300003034000003fb010005423300002bb7040001123350004fb3500001103540000192020005ba1040000912530006df712000105353000102354000089224000010b320000832350000f93510000f6335000730a010000107200000f03540000e7353000026a4200007522500051df300000d63140008d02040000d23430000d035400072810200074635000007225400052520500007025100006e25400006d25300001062000006b25400006a2350000c93540000662540000652210009151010003ae7030000572520006ab35100005325300004220400005125400004f2530003c134000004d22400004c2530003ae74300004825400004623400004523500003f61400076ca2100004221400000b31200051df1000003e25100003d22400003c24200003b2530000a235300054274000064f352000009712000010b4200082035000002925400002723500002025400054210400009335300001725300009031400001522400001425300008b35300008a3510000df10400000e253000450a3000008535200054672300000a254000000214000a07340000082334000080354000728a2100007f35300029835200051d10300051a10400007a3350002c51030000793540001b020500076c1030001d6a300000763240000d82040006b21020006d410100086920300091325000017733100007435300007131400005fa1000006c35200006834200006735300023520500006235400006135400006035100005f34200063910400005d354000037332000026b420000e4250000056313000054353000026734000344e0100004e353000279103000881b3000061d1020002c634200027e35000003a353000321732000039354000038354000261240000613103000035354000010a4200003035400000120100002e33500002b3530000253530000233320000223540003017210000193530000183540000ee33000001332400000f352000344e1200000835300000735200000635400000535300000435400059a3140000013540005b834000022435000095031200051d5000006bae3100042e623000960612000932340000765b230009196030002e57310005cf22100095c2040006eb10300072231300081ba1000022831000021035100058634100097b2350002dd7310007533510004eb1010008642500002377140006df1030005ba10200064110200078c71000011aa1200003c1040006d41020002cb7210002d33300003ada300005ea3130005ef21300029c60400064661400094d6200001b53500003e121000042ea02000638101000026b120009cf2040008893500001d61000004d43520002bb7310004eb7140002a323100047d1030005c9a140009f43500006b210300038934000030aa3000084d10100010121400000031000029e7300002e51000003f024000011b731000094a3000003f61300017b2500005d83510002c92300007223210001812050003022500005a51010007df102000610a2100000910100023771000047d71000011933000045c1040009182050005b92240001e61020006466100002797100002737200002173320004501040005ff1000005f910200095420500000e2130001d91030000df102000586351000654a120006d4a3200063d3300007f13500005483410001e37040006123210000993310005baa0200072222400081b7020005a561400034400000005d33000011a6240003513400000be1020005d410200089421300042d1030002112040005c91000003103020004221040004de3510006baf310006df1000007613320001713500002bb6210004f23130000a02020005ba10100009e20300001061200017cb4200046b32300034b2040002377320007c11000003712040003a731200047d50000018a1030004182230001aba410005a51020005a31020002a825000051a10200002321200047de1000009c2040002b510000001830100026033000038a6200000f731300047df2300075333100065c3120006411030003c725000051de200008bd2520002fca320006381030003dc10400026f34000029c60300020b3400006baf1000053c3400004e232300004a33100030a1000008113500002f13300005af204000226302000822a0300061d1040001ea7310004a93520001e360300089e25400017235200086920400043f3500006733500001e3731000613102000654b420006101030008902530000c82030000d1b3000019d35000032f6040007052210001d972100042a23200001e6040001d6741000483100000603103000026a130003ad1040000a030300054610000013d1030005b73410005f910400000f33000086d2520005f410100000d3400008113400002376120001093500006baf2100003c10200078435000083510100000333200003f71200062a3310008a7e310001ab73000006e3130001a874000002f20300032f6030005d4103000344f030003dc7310001ef205000384104000237b400006547100000802020002561000004cd2140002152500002730000005b73510006c710100000e2150001967310008442510000ff2400004c02510006eb10200026c0000005ab32100019171200019073200071123000018a7100005ba1030004ab2050005c91010006df1020006467200007df1000005a220300029420400051c2150005c52140000f4104000384100000654213000344f1200017c73000084d71000035910300067520300051de210001103200005a51030005427300005a31030004eb1040005003230003b9350000934340000344103000094b300000d21030002737140000266340006b21000000b13210005466120002e73400005821030001d6a4000017ca4200075a3400002803140004873510006547130003133200005d41010001e370300040c35000044d214000227350000237000000518215000516a030002a333000086f35100046d1010007ab6130000f635100032110400021120300098a30400024e2050005f46400004183230005f97130008153120002fca020000a41020002e625000030a1010005813230007c06120002fc104000673340000344e020000133500007c924500042d1040006a11010000882400000242050003ef35100044f2410007ba2520004837040007ab61400046534000047de200008373520001f300000018b3500003dc34100054921300019b3020001ea0000005a334000009a35000011a7400002e510400015420400010c3130000a2350000097352000799235000728a0300019534200001e60100013d62000034440000048310200029c10000025c250000384a4000001a2120000d1a4000047d10200051a1030005ff6410002ce104000516101000610a4100061d7210004203510007c01000002cb10400021925000061521000006810200014d21500080131400007721200046d1030000f473200005f1020000bea020000283500004c02410000d43210000bd3300002972040002bb1040002fe313000344f130007742150002b510300040d3400006ab3010002f13500002cba400002aa10300000c3420000fd2040000d17300006783410006381020001a8000000094b4000029c1040004eb10200050d21000075e251000542b4100055635100048f21500034073000033a2400000be7410000e32030001ea7010001723210001910000001900000001242140007ca32300072f21500018a00000027310400061d1030005f97040004b73300003d623200053234000026c10400012535000047d4020003da321000610100000669250000654b120001b120400042e10000042eb0200017c000000047352000728a010001993500006b21010004eb6140003ae1000006031000001663400004221010002bb6240005ba7240002561020000947120002fe2130001a87120005ff10100009234000015c3500000493040004eba420005a56130007813520005d41000004a210300004620400047df21000344e0300019d340000237104000384b400006fd25400039b3310002122130005f96040006f32540000b33400002fc1000005a333000022010300013d0000006dd2140003dc1000000a82150004831040006882510005a51000006de2340005b83410005a310100046d1040002682400002207120003a62400004843420008311000002473300007ba25000003f73200063135000002610200073a3240006be22400017134000048d20400058210200073435400034c3510006b7253000654a130001f31040003231020006a16300006b42520001ee1040002376140003ad1020001ea1040001e610100002674000005f713000610a310002973040003462030001e31040005a310000072431400001e7120001432200002736140001e010400069c2340000f40000000f20000000266300003943300000107300004837030009413500002e5a3000016e25100000e21200000973000042e10300013b33000038410200070535400057d3320000d2000000582b4100001e602000610b2100042210300030b3500000b33500007272030000513310000be00000067b2520005421010006ef3530001042050009b62030001961040006e63520001e132100026834000041f3420004843410000bea4200019010400066925200027361300014825100053a3420000043100009892400006612540003d933000003035000034410100049d3400006387030003401040006cb35400017c1040003dcb310006572340000002040002b51040001093400000940000000d53130003dc10300005f6100002f13400002d72040003fb3500002fcb420006442510004c6330000344f32000346205000425340000610b3100030a1030002791040006943530006923520007e83010007651000002fc10100042db420002b32500004f22130000f325000062e25100068635400068435100068335300009c25000062625300084c2030003444010003ae1040000680000006202540004e222300008a35000005f0000003c7204000619232000256b4100013d1020002561040005c96140005ffa4100060f23500060d254000542b40000187231000237b3000006b3300004de34100003f0000002dd10200066535400003b2010001212310006603530005ed2510001ee6210002ce10200011b1040000260000002cb1030006563540006553540004a210000001e0000003492500001e610000041b2130008102050002377120002b0205000291203000288b420002201040000100000002aa1020002a23500005c42530000f210300000900000029c102
  | 6 => 0x258330000191a2100025c265000243312000133e2000021434100002a6120002466120000ad6530000561030000551040001a72060000e32050000ac65300028c3540000aa65400004c221000104603000397a5200006d6040000ac6130000c61050001587150001041000000fdb310001caa4100004a323000231614000397b3200006d1000000f6b300002853530001ca100000048a540000e222600006060500013f10100024d2620001da25100000021500020140000024c23500013d10200026eb310000d13030000d62030003a1605000015713000133e4000033d36000027e353000170b4100009e6510000481020000557210003491000000bb10200004710100027a3640000451030001b8b010000b81020003603600000c6a04000270f01000015f420002773520001c561300003ca530003542400001301030000b5102000274354000262a4100004110100000c201000272335000157b5300003aa2100023d261000130a40000201f4100017621000032226000026a6140000fd7030000b010500003c1040001241030003da2600001ae10200026b35300004570100000372100017075000020e65100003a1040002b52040000896240000216150001b36300002663630002653530001e6a2100006721300038d7130001a810100010c6200002332630000f6a500000f8a2100000e70300025e354000013e30000086305000239e300000fda010000953120003343500000a6e3000025a35300000eb500000f9e2000007b653000256353000029a51000013e4000022f23500019b1020003f5e040001ca71000020861000009a2040001991000001ca64100020775300015621000011310200002a104000191a010000e4a510003373030000291040002017420002513610000481000002007510001ad2500000c510200021e612000013e4100006b6520001fd75300015023200001ea5300014f710000019301000017323000133f20000015f0300013db53000104101000163330000016a5400024a32500017632100002ab310000c560300021662000021d264000247353000013a42000424a200000c210100021c26400026eb0100021b2640001bc35000024536400021a23500003f36100015861400040220400004870300021826100001610100004550100000ea540000b271300021726400001510400001310300001c21200005e653000079221000240354000130b5100005e623000045e010003d83400001d9a400001a61000000a6e2000000e10100023d32400000e604000210263000093230000410620000294a0100000630100023a3620000a03500001f4b51000124b540000891000000a6b410000b2a2000005650400033f7100000b0b300000f11020002062060002373640001e675200031910200020c2640001097250000f2262000005104000045e420001b33310000031040000aa1020000892040000566420000556510003a160300006d10500006b104000360340000133f0100010171400006731200002d2210002042610001ca241000104a2100033fb300002303640001312100001cea020001d57540001d475200006134000022f36200034e7300000b431000010621200034d73000008960500022c3340000fdb410000953010001fc2240000e41020000f950300009e1020001581000001fa2630000d3a500001be2300001252310000601020001f72350000486540000272210001f5235000201e310000471000000df10200008a3010000607030000c13400000443500000f9f20000045f430001091000001f026100022033400004a33000031235000021d33100006b6400000d310100018935000021b3530001d510000000d3120000122200000155020001182310001d9b5000021535200003c653000201e3000007c30100008910100003a62100005510200000b21200033673000021135300029e2030001e42340003f5f03000003730000158615000133e420001e0264000364260000111210000015f040000c136000020f314000013f130001dd2610000f1b530001a87530001586300000092100000a6a210003f224000012522300023c350000060a210000c61000000c21020001ae1000001a17140000c01010000832060001d32640000fd2020003237200001112210000417500001d025300020636200004710200006330100020435400018b34000020235200019b714000045e4100020134200002965100009ea2100004510400007531200006030200005d3010000b81030001fe3610002543500001c52540001331010000411050000b510100002161000006d7040001c02640003873400001096230000e4b53000101e240001301020000135040001d0b120001f93640001f7362000045e200003c83500000b01020000b0a4000004160400001e65300003a1050001ba2350001f63540000fd7020001f53640001b92640001016130000161000000dfb530001b72340000352040000ad10200026ea0200036e3600000601000000812060000953520002b4b0100001665400005e101000015f140000aa1030001b4265000221204000261340000041100000056e2000019b6030001c57140000136420000f9f100000d3b420001af26300000e6540000c072400001c3120000533010000b9e200001ea3150000da71300015ab400000a52120001e93650001e83450003c72600000272310001e73540001a92620001e63520001e53640000ef2060001a72610000a12610001e4362000013f120001e23340003f5e010001e13350001a625300033fb400001a523500009536200002a1050001a226100004c3010000fe100000124100000013f020002bf2400000b27150001246210000362500001da35200016224100004770400008f31000002110500033fa5000019b605000179100000201e200000c0b530001d53540001d435200002ab1000032735000000334000020235000009820300000c20200001e1040001d332300007f2120000bb3500001fc1020002014030001952620001d23530000ce232000056e10000193225000101100000013f41000015e120000a6501000192235000101e43000157a020000151010000481030001902620001c836400006d601000041b2100015a7540001c63640000fd1010003a110000004760400009e7030001c43650000c923000009a3040000f81000001c03530000dd650000158b13000072a510000e4a410000203400001a1100000133f2100008970400030920500022935000018823600002161200005e620000015e320001862610002c235000000e6030001852360001bb334000184264000021652000153b5200018323500001a3500001b932100009e1000001822150001b73620004163500000313120001812150001b431400000e10000015f6030000031050003b8a4000001e6410000721020001b036500000122300017c23400017b2320001123300001016140000ed1030000bd221000177262000133f4100006d1010001ad3520001742640001732610001ab36400006b1010001aa35400004b2060003f47300001d91050002d973100007c31200017122100001b22100016c2640000b62100002633500001a53640001592060000b9e30000133f3200015fa0400002171300006d70500015f61200000335000015f2040000f863000000122100001121600019f363000045f420001d9b300000e41000001586120000167030000fdb010000c06210000ae210000157a0100005b10200032d36000013010000015f605000015e0200001930200034d72000015f21400015d26300019a31500015c26400013d7530000153010001983630001113210001973610000da10300001030100000f30100019533500000d3010001253230001552150001542250002983500001796040000dd10000013374300015372400000a3010000b2613000101f300000f8a310000161020000166030001512640000002120002c07300000151000001796050000a6e2400001310100014e264000055103000221206000101f200000b2a500000b872100032c25000020d340000124754000016a5000000e1020000f9e030000362300003f5e030000aa70500007bb0200018331400018232400014c265000133f40000048605000101f1000014a26400017e3250001472610000da604000072b430001a610500009e2050001d82040003d710000009e60100017c36100017b36400017a3640000bb3300000f9404000048704000015f430001763450000481010001412050000167040002cf205000045e430001587340003b62300000ad10000011a26000016f35400016e3620001402650000b9f010000bb101000003b2100016d3350000b910100015be1200006bb400000b9e420001537230000411040000ae2210001eb7300000aa7030001663340003b8a300000eb331000015400000013401000264104000138235000056502000201404000424b20000162324000161352000041b100001e12100000f61000000486030003e51000000b010100015e3650001cb3020000f72410000fda0200007275100015a3540001593510001ba21500012e2360002015030000e4a210000583210001292350000a61000000bb1000000a6e4300025a1030000b0b5000018c3320000fd7530001262120001553240000f9f400001232640001222640000feb210001212620001fc10400029b6200001202140001503610002e435000003226100009e704000048a3100020150200010150200008960300004770300011e26500011d26200031d2600002673500000b26150003ac65300002a10200011b262000029103000201f300000f1753000013f100000ae3210000b0b400000f9501000003b1000014c33400014b3240000b27140001701050000211030000606210000a6e41000089a0400003a7240001473240000aa6030001c33100002aa3300000bd23100011526200027a2100001e610100011426100001e1020000b96300000b2610000015e1400001610300010f2620001e610000010e23100010d26200001510300010b264000142354000047b500001016120001fe3600001413140000953130001082620001072640001d910100013f35200027f720000041b52000005a5100010425300010326200013d3530000e475300000e1030000f6a300000b9f210000173310000ed70400016f2610001393640000ff264000003b300000fe22400003ab530001373350000df75300013633500000eb100002433620000fc2620000dd74300023630300013436300006072500004f2100000f924300013235300015c2040001bd3500000f873100014f1050001d9b400000051020000f625100010140300033f61400002171400012e3250000d374200023e3500000031030000b2a3000012a3340001293620000492210001ca720000128353000101e400001263640000a6f300001243540001233530000f940200000426000006d1030001833400002647300002bc0000001203630000f02620000ef2610000a6f200000e4b210001d460400011f3640001a03400000b9f320000c675300011d31400002ab53000013502000029b0200002aa3100014f61200038c10200011a3530000e926100018a34000011936400015aa4000012b3400001183250000b2b200000601030000672120000c07530002aa3400000f94030000f6b400000672620000c6604000112364000021b520000e32250000f87340001a61030000606230000dda500000e126400006425100010e36500010d35100010b3530000173300000f9e2300001eb41000056f2000004772100000631200002d21000017720600010636400001a3100000d72640001a6b400001dd2600000d42610000d22310000c27020000b0753000056e310000b9f300000ff35300002721000017c3600001241020001563020000fd3530000232100000fa3530000acb510000f7324000003b520000ca2630003ad2050000f43540002011020000c826100023873000001c2100002d72600000c525400040e3600003e57040000f23530000c42640000b234000006d7030000f03140002347300000a65020000471030000b2b30000056e320000451010000602210000c126400023173000002161300037325000004a23000005b630000003a500000bd23200004110300000e7040001ef1030000e83650000bc234000384e0200036a34100029e250000015e0400010462100010c105000013e1300003a10000040d7030000b26120002483300000e7362000005751000047350000201f400000bb7500003f22030001716030001382150000b72150000e63530001041050000e53640000b52530000b42350000012100000b22140002513600000b12640000e13530001e61020002743600001d46030000fe10200014f6130000af2620000e035300033fb200000b9e410000ad2530000df3530000ac2530000ab2620000dd34300004433000000a2220000ac71300021e7400000db3640000157140000a92610000d936500015c2060003d7102000104203000015e130000d83620003511000000d73130000d63150000d53640000486040000d33420000d23620000d13150000a32140001ed3620000a22250000cf35300027f6100000ce3610000a126200002a1000000913400001032610000cd3630001d41020003bf2500000a64030000cb3640002592050003191000000a02620000727430000492310002bca5400009e2510000a6e4000007521200002110000009b26400006d7540000c835300038c1000001c910200014f1030000c73510000c635300036c3500000992620001fd6100000982650001d0a010000564040001923500000972620000f42620000962620001273400000403010000c33640000ea350000015102000089621000015e430000c13530003aba510000c0353000056f3000020772000009323100015aa500000a6f100000897030000607210000bd3650000ac71200008f26400008e22400008c23600020073000008b26200008a23500008922400005eb520000156120000fd7050001fd74000018220400024834000001c262000021614000056e400000dd1050000862320000842640003316410000a6e310002fb653000083261000047b2100000132100028c26000039ab3000008022500009ea0500000a3120002323310000d310500007e2140003237100003bcb30000045f4100007d22100000310100018c23200013d1010003c72400000b035300007c263000013e3200007b25300007a2640000ae36400007823200007726500006d6050002410000000557200000a935300007426300006e2050003f4b3000039d2620002202600000a83620000a536400007126300018520600037323000030222300009e6210000a43240000702640000a33630000217150000c510500032821600006c2350000212100000a13540000202100000582210000682620003fc3010000662620001602050000ac7100000a03510000c560500005640000015ab310000bb73000020150000009d3640000192210000092020000642640000c01020000632630001d91000000993340003142050001bc36000004772500009832400006126200001221000004574200005d26300005e72300009b32000031ee100001d47310000417520000b8105000370a52000410100000201e400000b5105000015f320003cd33000007b72100009336400030533100027f7100000913630000903630003f5e410001ca73000005926500008e36300010960300030234100008d36400008c32500003a75300008b3540003f5f02000015f0200000563000008970500005bb300000873240000ac10500008631500008532500005726300010c103000056242000083332000109104000055251000054265000081334000104a0300010420500022934000030a340000053225000015f1200001340400014fa510001ca6100002023600001041030000aca510000522340001b374000007a31300005121200007936500007836400041633000007731400007631400002333100026a6100000753650000564010000fe1040003e120500024d2600000fd6030000733640001ae732000349b3000004c26400009e10500007234300007135100004b26200002a75300007035300004923200004a2310002fa2260003f41030003497300000482540000df74100006c36400017b33200006a35400006933400015a1040000683510002852600000673630000462610002641050001571030000442640001ce7130000432250003521020000bc21400004223500006532400006435200035425000002a71000003f234000056402000061314000015b0100005f36400003b26300019b7320000891020000c934000000723000005c36400022a36100003a221000003b20000045e310000ed703000038235000157a410003d1360000037264000036264000056e120002b835000006d60300003521400008b3600000a436000003830200003426300026ea0100003326100018b3500000322620000155000002d834000001350100005834500007b1050000da7030000ac61200020c3310003e5b5000002e2240000037520003ea34000002c26100011d340000054334000072105000241a5300002925100005236100002972100004760300006b105000157a5100002523100005136300013d1030000242640000503640000c5a2100004f364000022261000157b3100004e36400000c20300024672000004d32400004b33500001f2640001a6b500003b810000030935100001e25300001d2620000fdb2100001a26300015aa2100001826100001726500001561400005e10500003c6030000c61040000142320000c51040000132420001e9210000044351000182205000043364000352b5300013b35000001126200008a225000349b500000102350000f521500000f26500004232400013c35100006a26000000e25400004036400000d23500000c23200003f36200036620300003e32100000b2250003b8a5000003d36200000a2640001d9a310000135000000303200000fdb510000082650000e125000003a3530000072640001c900000015a731000015e420000063020001587400000383120003971000000062640002b03310000373520000561040000363230000551050000353630000022650000b81040000aaa21000104a050000bb72100000374000003435200038d1030001f02060000b510300015a621000000235000033335000003a400003a160400003036400002f35300002e36300005640300002d325000013402000216a540000b9503000005b300000c56130000ac10300002b3250003c01010001c82050000d921200002a3530003f5a01000028364000290a510000273650000263530002fd1020000253620000233640001b3a410000223530002fb102000384102000119321000020365000384e430003552050000fe10100001f3320000fd10300001d35400009e10100001c36300002a61000019a32000006061400015871300001b33500001a35100004540300009e604000350360000019321000056e42000133e30000104a4100001436500003a1020003f5f010000bbb4000001236500007f3120000fd6050002906510003a4204000011335000203a53000003310000207b3100000f3130001ca7230001a860300000c3610000f1103000239f410002613500001ae70300034e10100031236000000b3640001335020002031040000f8a510000037500001337210000093350000083140000ed1010001334030000073130001373520002467120000417030003713500001307320002e92620003e57030000891040001fd1020002583500001a810000000435400000335200012e3510002077100000f9e100001f41010002e620500000134500031633000005b7410000454010002346130000291050001f4104000023321000056f120001ef10400002110100029072100007b10300001b3210002142410000b9f4000032520600038310000019720300015be4300001e1050001ce6150000b0b210000dd103000262a01000290a310000f8b310001307500000da1050001ce61300034d1010001a33610000161050003e81010000bbb210001f32400002cdf310001ef72000009e60300019021600031ee1300001310400034a10000015bf4200006b1020000c51000002c3a520001d9a51000384f320000fda410001d460500000e1050002613600000312200000154040002f43120001ad260000013403000384f020000202120000f9e130000a22040001a66030002c7102000153620000305203000101503000089a2100005332100002732100005e1030000c610300001d261000133f3100000e31000022d31200010173000002aa510001db20400000510500015a0000001c9a530000156130001580000000607230001797040002d724000031c1010001570000000f950200027f6150000fd7210001587350001ce1040001335040001c91040000f8740000153000000383a050001883500002bf250000013f400000c010300030f2030002341010001c5102000056f10000171100000384f13000234615000031212000101e1300006d621000157a21000207a510001a16210000bb1040002386130002572260001b81010000b91030000154020002381050002cd503000013e4200005610200020a61300019b1000003633120000551010003c52620000f9e420000565030000b0a50000207a4100038f221000004262000171704000323100000056f410000ed7430003231010001b31050002341020000fd70400015f70400031e1000003bd21400015420500016332300031ee320000b0103000075213000383605000312340000231105000045f300000ad1010000ac10100034e741000262a21000101e230003181010000551000003b310000002ab510000a6f410001583130000bd33200004810400019b6040000a83600000454040002913300002752120000f9e12000231714000270f130000192010000bb3400000e472000023964100006070400008d2100001aeb500001b373100029b6210001a11050003562030000477230000455030001723210001f4b410000896040000c2b500003845000000da60500020ea510001587300001b3b4100029610200020d3500001d07230002086350000a6a410002c23600000da74300039926400020365300019b105000041a5000003c10300026e7140001330000002c7a410000e4b41000191a530000eb23000029425100003a1010002b4b510001efa210001300000000b9e0100004550200024961400014f7120000d135000019110400033fa4000005f2050001caa5100020a10100020a61400007b10000038d6030000486210002cb21200020e61400015f100000191b310001b32310001fc100000386b310000291000000477500001d0a410001c5614000101e140000f83310002f21000000291010002f31010002c37520002cde0400033fb500003517510000fd60200003aa010002752140001d0a51000158613000207b52000179101000270a41000171a2100007b10200031ef200000b9502000013f3000034a7530001130000000bb7310000b97210001ce6100001aea400000b94030000eb3300000f9f4300037726200034975400001e10300020d36000031ef100000154010001cc20300010c0000000a6e2100003ca500000033300000b9f340000b9f200001097040000161040001c571500006d1040001f22210002922040000b73400000ea36000001310200003c7020001bc3400003a932400028a34000026e62100015fa140000155040002316150000135030002be3210000b07210001010000001b8b510000157120002cde010000fb2030002b020300013071200021e71400000e10400026b1020001d0b520001f41050000fe0000000a65030001202040002346140000fd0000001fd61500039935100015f1050000b51000002d9b020000a67300000622120000f90000001c9653000294a410000f800000015a1020000b2b50000153a540000ed6040000e4a3100006da21000013e020000f60000003883030000c62040002076100000601010000f873500005e10200015710400035d25300020ea010001b033000005b103000013e100000a834000014fa5300020a21500006070500002031200004e3010000f8a41000290b5100011c3610001b8b32000191a4100010f216000231713000239f210001b863400014f10400024b3120000ed000000239f100002cde420000e92600000302120003873240003237530003f433000009e6050000a22050002c2340000102313000056f32000270401000285204000208734000157b210001d51050000b9f310003d8360000015f1300032f330000239e100002491020001eb6510002471020002ea3500000a6e2300014f7130000943420001ce10500004e2200000fd7010000b940000011820300000ea5000028e220000045f4000031e501000377353000056f430002cde4300029bb410002381010000df0000000042200000166040000dfa410000da0000001046040003aa2040001e5210000338235000047105000270e130000f87300002f7221000238a4100002a7120001a0350000005100000045102000101f4000026bb530002673600001efb410002c710100015e210000239f310002572210002b41010002c62210000f9f030001d32300000411020001916530000031000001301040001732600001efb51000231101000006212000102230000048a210001ae10500021432100006d71300035c36500003a1030000fd60400007630400000b21500023110300035b3250000c600000003c7040003222610001717050000eb3600000493320000313200003207140001aeb40000249a02000048705000016b500002707410002633300002a31000001d9b410002fcb30000351351000270e120000c200000015a10000021e2130002df2210001ca6210001a11010000413500000c00000000607430001582130002f275400017962500031525300029b10000020aa0200019b70400019b1010000bb000000113a530000b90000001d91020001ce71200031ee3000017162100002a1030000b80000000183500001bd3400000f6b50000247b5300010ca53000270e03000101e1200001f32000011310400030e26200030d2640000b20000000b2b1000027f1010001a03600002901000000b010000015f604000101f23000270e010000b2a4000010c720000207a3100010c1040000b00000000f9e410000565010000c56040002c131200020e1010000acb100000fea240000ac0000001b87320000f9f1200015f6140000aa0000003072150003042630000a600000031c7130000ac7140000f9a430003207130000a43400002602120000f8610000179b21000332353000130a500001b3b510002112610000fe1050001a6a40000013f320000f6a5100032e3240002941010000fd104000239e310002902510000f8105000024350000056e410000bbb300000a6a31000239b410000f61040001b3b3100008e34000010c7230002081010000dd2500000e4b5100019320500014f65300035110200003c70300025636000021e715000047743000013f4300004540000027f1000002031020000f11040002f32530001d07130000051030000454020001e3340000003102000003b400000ed1000000bbb50000045f230000417430000606030000ed10500011822300031d3540000aa6050000423410001a61020003873500000b87230002673400001046240000f8b41000270e320000e4b310000b57210001f410200003cb500002cd5000003123150001e83120000b9f41000238a5100023d2040002c3b510001571050001fd1010000e410400030e35400029b7210003aa2060002c37120002491010001eb10200017064100022d212000201f20000309364000133f300001b861400001f33000014f1010000dd1020000972160000da1010001c56150003063540001015000001e821200002a7200000a6f4000026471200007200000015a3310000c26030001b3a2100006d000000013e12000206204000018310000021730000124620000239e420001cb31200002a7140001652160000c5a540003f5f040001d51030000c0100000045f210001be3300001be21300019a3300003793600003cd35000031910500029b6100000c61020001022130000c510100001550300001340000012a2050001ce1020000c2a53000056e430000157320002ca2540003b62500000455040002cd40200006000000005e0000000eb2310000bb7400000da60300033fa3000015a6030000c210000005b0000000607150002c523500005e7240002c42620001096040000c210400005ba41000056f42000397a0200004a3310002cde4100006c21500029b7540002d0303000290b310000b8a540001587140001136530000ac61000010233000015ab420000b5a530001f4b530000bb1050001b81020000b91040002907100002391000002e6334000157b410000b2a14000239e320002b83300000b810100010c6530001301050002e431500010962400000373100014fb5100029ba310001a67030002907520000b510400024d2500002cd4030000560000000463200001c51010000ada530000b21050001ae10300026e7210000a6f23000067313000157b510000aca530000aaa540001241050003493300000a66100000b01040000b9e4000015372000029061000023a2610000ad1040000ce3600001ce7140002704040000da1000001a810200005d2260000ac1040000c56210000aa1010000982400002cde230001ebb510000a6104000015e030001a61010002bd2120002ae2620000f66510002ad262000207a120001a11030002ab26100033fa2000029ba5100004800000009ea510002a92350002c37130002d23620000ed7050001a226000020861500004700000019b1030002cf3640002ce3540000e4b010000e1230000045000000045f20000003a300001d5b5400006071300009e104000060724000292206000290b410002cc3350000410000001ceb5300001550100004172100010c10200000eb200000a6b3100003a00000017e2320002c43530003b8a52000021712000089a2400029126100021e630000045f010003f5e020003ec260000262b2100001c33100026b7530004263600000b95010000891050001caa31000170a500001247230001d4703000239f20000101e3000027050000026ea3100035320600015631200007ba530001aeb54000289264000013e4300002a0000000f11050001b225000018b36000002900000004a36000007b1040001d0b01000130b30000056e300001097050001a8b530002011000002071000000aa100000013f420001701020000a65000002852640001ae712000349b400000fd3210000ed1020003b8a42000021000000200100000239f4000028126400004772400005d221000003b500001a1b140001fd1000001d0a1200006d1020002aa31400039710300001e0000003e873000000d21200032c2030002a836400027c2620000a6f240000c2704000041723000109703000179b3000019bb1400001600000010cb520000b2b400002792630000150000002ba33000040924000001300000005e7200001ce6120001fd614000045f3100024775300005ea5300002a614000056f400002732640000fc21600029f363000133e01000262b410002722620000e41050001ca7210001571020000c265300000e000000101e2000010960500026e254000023221000179721000060105000397a4200029731500005e10400031910400010171300029536100005b1050000dd1040000da10200003a62000026526400010c10100027040200010910100030a350000045e400000b86540000050000002622530000030000001041020000f8b510000b56530000b26140000b8100000056a420000417040001d410000025e26200029f340000045e30000055a510002cdf0100029b710000104605
  | 7 => 0x16b5300000a10500001e100000011a6000001350200000aa50000012e5400001ea21000012f30000015b53000012101000016b6000001be42000012e24000000a10000014b5200001bf51000011102000031e20000004a6300000eb6000000a650000001310000004b2000003272000000071200003560400001ae41000003a63000008f40000036703000019100000004104000002a6400001be4300000aa5100000310400001ea06000027f50000002101000035100000001a2400000110000001250300001010300000660300000110500000b70400000850500000a71000000670600001a10000001ae3100001f72400002bf4000001e60600000aa2000001bf13000030750000008f43000018100000008652000021100000007661000021224000012b5200000df31000013e0300000df03000006661000011b5300002fb60000007a60000032f3000000471300000562500002026100000df4200000c704000000a64000025a5000000f260000010b5000002332300001b40500000960500000010500000610000001bf12000006605000022721000004a50000007603000008104000010b64000007105000034100000000b4000001f26100001fb30000004a40000002604000019721000032e1400001e261000014100000000714000004a60000013e3100000ca6100000da50000010b2100001af10000005106000027f30000019740000025b5000001bb51000031f5300003460400000e102000029a6000000de4300000270600000864000000d101000009703000012e51000036b6000000c610000032f1500000c10200000b703000010210000001b5000001af4000001b50000002d60400000de2300000fb53000004b61000004663000013e32000022b30000031f5400002c720000026a5000003100000000fa4000000366300002eb50000027e0200000360300000266400000a10200001af21000006206000001b21000000a50000001624000012e41000012e5000001f32400002874000001a74200001b71300002110200000d400000005723000019714000018761000004b51000004105000018b2100001775200001860500000310500001e60300000eb03000012e4300000210500002bf10000008f3100001fa5000000db4200000cb5300000de0300002cf30000005606000013404000032f4000000bb63000001106000006604000010100000002605000031f03000000664000016753000014a5000002ea30000022b2100000ab5100001b712000020b60000012e5300000270500000570500001575300000ab50000012f23000005703000008f10000028b6000000d75000002120400000de01000003a5000001922500001822400001475200001062500001726300001ae30000010721000009b23000030b60000012500000000b1000000010100003460500002ea40000027f4000001350000000cb3000000710000000172100001072600000e705000010220000019703000008e43000031a53000012f21000007a40000005a21000025702000008101000007103000010a4100000de4100000f100000008f3000000a61400001526100003010400000610300000510000002be5400000670400000510300001426300000470300002bf53000012752000036b4000001324200002274000001931400002d60600000061000002635000001836100001175300000de31000013401000021706000000b61000010a6000002b00000000850200000df52000020b3000002373000000df20000009100000004a2000002276000000160400000260600002010100003250000001472100001340200002cf4000001076400001fa40000007b54000008e3000000a250000013e12000008b40000006b2400002eb60000019102000005b6400001810200000410100002fa6400001435200001126400001240100000310200001f10100002f10000000210300002f10500001e101000012e4000000f75300002eb30000001101000023b6000002ea14000007a5000001240300000210000002e10500000c71000002da65000010221000031f2000000d40500000cb51000012e1300002c104000001a6000002bf3000002ce31000024e0300001170200000df21000012e21000005605000008e41000022b6000002570400001235200001fb60000004b52000011353000000102000003b5000000f261000002b5200001876000001e60400000d742000032e5000000c75300002ba5300000ab2000000b763000001b6300002b104000008e3100002be23000032e2000000ca2000000a751000027e5300000ab6100001036400002be4000002d100000027f5200002c500000024e0200001e605000008e20000004a01000008e3200000ca50000018a6000001110600002f70500000e605000027f5400002eb4000000e264000027000000027f10000009723000012e1000000ab4000002ce5300000360400000c264000005621000000b1300000262100000de5400000b22400000de5200000f35300000d401000008f50000008e4200000a26300000a713000010102000000a20000022b4000002cf54000024e5400001c60500000d500000030b30000024f5300002210000002aa6400000061300000840500000cb2000000962500000926400001510100000c71200001f740000024f5100000f10600000a71200000e30300000de21000002603000029a6400002560400000aa4000001fb5000002b50500000d34200000071000000c35300000b60400002910500001273000000b36300000766000000071500002ce50000012f1000001ca4100002b653000027e4000000a351000010a40000007754000026703000015b40000027e30000022b5000002ce20000025360000026b60000031e10000006724000025602000027e5000002a603000005764000000a3000000560400002a10000000e106000029605000008f20000019b40000028a65000019705000009323000031e4000000d105000027a5200000c10600000ca51000026a6400000b10200002710300000d403000027e1200000ca3100001f100000020a4000000e60200000a10600000825200000726100000de50000008e5400000aa6100000626100000840100001be0300000522500001010100001870500000063000000475200000910600001160200002510400002ea6000000375000002a664000024e50000008402000002752000003b60000031f10000024f02000023704000025b30000024a53000009603000014750000014b40000018b60000001763000008e1200000962100002410400000aa3000002966400001160400002961400000f10100000a612000001b60000007354000032e3000001be02000027e4100000632400002a10500000536400000426300000ab6000000e60400002010000000023000000de2000001a710000003263000003703000001a30000002264000019340000027505000004b01000010b3000000071300002160500000c60400000b605000001224000028100000028665000027f4300000270400002765200000d404000026664000001b20000008105000010b60000007106000023a6400000c10400001e20600000b10400002160300001be54000023105000006106000008403000003702000024f04000027f0200000510200001bf5300000a103000013e02000018721000029a2100003610000000726000001af2000002310000001c603000026750000004352000000615000032100000025661000029b62000022a6400000026400002710400000cb6000000335000000ba04000002352000005a05000026105000008e5200000270300000c612000021a24000024505000027e10000014a40000009104000021105000000b30000001363000018703000029100000024f1400000cb50000024653000026100000034603000010a51000014b2100003261400000ab3000002be1000000fa6000000c614000020b50000010321000024f03000013e01000005603000034a05000025105000008f1200003420500002ce30000004106000028703000034606000003106000032715000010a6100001a000000002106000010b4100000ea6000001f105000003a60000024f50000001a5000000031300001e104000001b10000001102000002a21000032f20000022a50000010a5000002ea50000019606000008e50000031e03000005706000014b5000000b606000000b6000002a60600000662100001da04000032f5000000660100000b603000010730000015b60000013e4300001d105000007703000023664000004b4100000840400002870500001ca63000013f42000008102000007101000021a0400000660600000850300001500000002be2000001c104000008f51000009705000009604000006101000027f4100001be50000000106000003602000030100000024b5100000510500000840000001bf0200001300000001af3000000fb3000001ba5300002c100000022664000000a60000031f5000001b10400001be13000009a2100001072400002410000000061200002e615000023b50000031f40000008f4100002e714000020661000000a4000002d603000024f4200002e610000027e4300000762100002e716000009a51000012000000022105000012a3000002610300001460300002440000000df50000021106000019a2500001f661000002601000018a2400001a10300000410300001e66100002ca31000017a6300001910600000310300001e62100002ea20000009706000018105000002104000032e40000025a6000002cf2000000520500001c604000017104000020105000004b6000000110400001bf04000015a50000025102000030b5000001470300001000000002cf50000029621000016104000030b4000000061400002b620000010a3100001c663000024e1400001e105000036705000015b30000024102000002613000028b40000013e40000015104000023b30000014a63000026b52000013f0100000710400001b505000013a4200002f70300001410400001836000001a50000000610400002972500000f00000001310300001b65300000010400001b613000005104000007a2100001d10600000fa2100002e340000015b5000001bf0300002eb2000001ae4200001c105000024503000025a3000002670400000de5300000aa6000000f621000025b6100002e21400001bf50000006a21000004b40000025a01000012104000028721000022340000000100000012f4000001af43000011a64000012e23000004a5100000df5400002576000002a60400000d00000002160400001062600002bf2000000c00000001062400000b00000001766300000f66000000410200002ce40000004603000003100000022360000013f03000002102000010610000029221000004a4100000b20400000110300001666000001010500002110300001ae40000024e0400001a104000028340000000a6100001566100002333000001810600000900000001350400001710500001ae1000002010300001466300002bb2000001b10000001fb40000024714000015100000012e20000023b2300001364200000fa6100000de4000001c60600002bf5000000f10400000fa30000016105000013f0200000ca60000012e5200000010300001bf4200001f103000000b5000001e103000015105000022b53000019b2100000170400001b40000001240000002e71000001410500000b100000012e30000019706000015a40000021b61000013f40000008e5300000df40000035606000012f54000008e4000002f704000028b2100000670300002be5000000ea6400001d102000008f52000020b54000014350000004b5000001166400003560300000e10500002a60500000ca6400000a61000000ba2400000d103000004b2100000c101000025a31000008f5400001af3100000b105000008000000007000000009606000020b4000000aa6300002be3000000600000000a10400001fb2400002872400000fa5000001af4200000500000001b10200001eb5200001062000001210500001be14000011105000009a64000008e1000001310000001f34000000910500001db63000001b3000001e70600000b71400000f66100002e740000012f5000001cb5200000670500001b503000010106000013f3100001ae4300002960400001a10100000ca30000031e5000001910300001ae23000025b6000001810300000de42000012f20000013400000004000000010330000002602000021606000002000000000b20000014b6000001c10000002d60500000f10500002450000000d505000025b0100000100000000e66400001610200000df43000025261000030350000012f4100000c66400000df0100001870400001c62400000b624000004613000008a52000007a6100002960300000810300000710200000a663000006a61000004a21000012f5200000a61300001be0400002461400001ab42000035605000013101000005a25000006105000019b14000026b5000001b614000018b61000010b40000005101000017b52000006a06000022b5200000000000002372300000d104000007b3100001ae2000000c10500000966400000b106
  | 8 => 0xe53000000f52000000f54000000000000000a52000000103000000e12000000e41000000505000000f43000000652000000104000000f30000000f41000000e43000000100000000e13000000502000000b41000000e40000000e30000000f51000000e32000000e42000000f12000000405000000f10000000741000000252000000e54000000e51000000400000000402000000e02000000e10000000341000000105000000403000000e52000000f02000000404000000102000000503000000f50000000501000000f40000000101000000f32000000f42000000f53000000500000000401000000f13000000e50000000504
  | _ => 0
def Z_I (s : ℕ) := bar 290 (Sgen 290 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 91 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 241 0 = true := (@span_join (Z_I 4) 150 0 91 h_4_0 h_4_150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_450 : span (Z_I 5) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_600 : span (Z_I 5) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_750 : span (Z_I 5) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_900 : span (Z_I 5) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1050 : span (Z_I 5) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1200 : span (Z_I 5) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1350 : span (Z_I 5) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1500 : span (Z_I 5) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1650 : span (Z_I 5) 104 1650 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1754 0 = true := (@span_join (Z_I 5) 1650 0 104 (@span_join (Z_I 5) 1500 0 150 (@span_join (Z_I 5) 1350 0 150 (@span_join (Z_I 5) 1200 0 150 (@span_join (Z_I 5) 1050 0 150 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050) h_5_1200) h_5_1350) h_5_1500) h_5_1650)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1650 : span (Z_I 6) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1800 : span (Z_I 6) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1950 : span (Z_I 6) 150 1950 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2100 : span (Z_I 6) 150 2100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2250 : span (Z_I 6) 150 2250 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2400 : span (Z_I 6) 150 2400 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_2550 : span (Z_I 6) 22 2550 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2572 0 = true := (@span_join (Z_I 6) 2550 0 22 (@span_join (Z_I 6) 2400 0 150 (@span_join (Z_I 6) 2250 0 150 (@span_join (Z_I 6) 2100 0 150 (@span_join (Z_I 6) 1950 0 150 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950) h_6_2100) h_6_2250) h_6_2400) h_6_2550)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 15 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1065 0 = true := (@span_join (Z_I 7) 1050 0 15 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 55 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 55 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (364570629552175086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 6 290 9 (fun x : Fin 6 → Bool => (364570629552175086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 6 => (0 : ℕ).testBit i.val), (fun i : Fin 6 => (1 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364570629552175086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [7, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [14, 12]] 15

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364570629552175086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130125__k10

theorem PEqualNP.Outside.V_meta_130125__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364570629552175086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364570629552175086 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130125__k10.upper, PEqualNP.Outside.V_meta_130125__k10.lower⟩
