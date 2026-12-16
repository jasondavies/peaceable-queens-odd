/-
Height identity, arithmetic of the phase classes and uniqueness.
The discrete minimum, geometric reductions and lattice counts are external.
-/
namespace Peaks

def numerator (h a b c m l r i j : Int) :=
  (-8*a+2*b-8*c+8*m-8*l-8*r+2*i,
   h-a+2*b-5*c+3*m-l-4*r-2*i,
   2*h+8*a-4*b+4*c-7*m+6*l+3*r+i-j)

theorem split (a b c : Int) :
    numerator (b-2*a) 0 a 0 0 0 0 0 (2*b-8*a-c) = (2*a,b,c) := by
  simp only [numerator, Prod.mk.injEq]
  omega

theorem compatibility (n h a b c m l r i j : Int) (hn : n%2=1) :
    let y := numerator h a b c m l r i j
    let s := (7*n+1)/2-h-3*a+2*b-3*c-2*l+3*m-2*r
    (7*n+6+y.1)%2=1 ∧ ((7*n+1)/2+y.2.1-s-l)%2=0 ∧
      (-3*n-1+y.2.2-r-(m+i+j))%2=0 := by
  dsimp [numerator]
  omega

theorem direction (h a b c m l r i j d t u : Int) :
    let y := numerator h a b c m l r i j
    numerator (h-d) (a-t) (b+d-t+u) (c+u) m (l+d-u) (r+d+t)
      (i-2*d+t-u) (j+d+u) = (y.1-18*d,y.2.1-7*t,y.2.2-8*u) := by
  simp only [numerator, Prod.mk.injEq]
  omega

theorem uniqueLift (a b c d t u : Int) (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1)
    (hc : c=0) (ra : -1≤a-18*d ∧ a-18*d≤1)
    (rb : -1≤b-7*t ∧ b-7*t≤1) (rc : c-8*u=0) :
    d=0 ∧ t=0 ∧ u=0 := by omega

theorem signs (j k : Int) (u : j=1 ∨ j= -1) (v : k=1 ∨ k= -1)
    (h : (j-k)%4=0) : j=k := by omega

theorem labelCount : 9*7*8*4=2016 ∧ 2*2*2*252=2016 := by decide

theorem floors (w b : Int) :
    min ((w+b)/2) ((w+2*b)/3) = b+min ((w-b)/2) ((w-b)/3) := by omega

theorem sideChoice (w b j : Int) :
    w-b+j=0 ↔ j=b-w := by omega

theorem bothTight (t w b i a c : Int) (hi : 0≤i) (ha : 0≤a) (hc : 0≤c)
    (h : w=t+a-2*c-i) (g : b=t-a+c) (hw : t≤w) (hb : t≤b) :
    i=0 ∧ a=0 ∧ c=0 ∧ w=t ∧ b=t := by omega

theorem noHalfTurn (n h : Int) (hn : n%2=1) : n-h≠h := by omega

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem imbalance (p w b k r : R) (hk : k=w-b)
    (a : p*w+(1-p)*b-r≤(w+b)/2)
    (c : p*w+(1-p)*b-r≤(w+2*b)/3)
    (lo : 425/1000≤p) (hi : p≤426/1000) :
    7*k≤100*r ∧ -7*k≤100*r := by
  by_cases h : w≤b
  · have := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0≤b-w by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0≤w-b by grind)
    grind

theorem penalty (p l f : R) (lo : 42522410/100000000≤p) (hi : p≤426/1000)
    (h : 0≤l+(847/2000-p)*f) (k : 0≤l+(1/2-p)*f) :
    f≤600*l ∧ -f≤600*l := by
  by_cases a : 0≤f
  · have := OrderedRing.mul_le_mul_of_nonneg_right lo a
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0≤-f by grind)
    grind

theorem discreteMin (p : R) :
    p*(1/72+1/28+13/2)+(1-p)*(1/72-19/4)=
      1/72+p/28+(45*p-19)/4 := by grind

theorem winnerMismatch (u : Rat) :
    (u+1/28+13/2)-(u-19/4)=79/7 := by grind

theorem transverse (s m j b : R) (mh : m=1/12) (jh : j=0) :
    s*s*m+2*s*0=s*s/12 ∧ s*s*j+2*s*(b/2)=b*s := by rw [mh, jh]; grind

theorem completion (c zz zy yy z : R) (eq : 2*zy=z) :
    c+zz-z=(c-yy)+(zz-2*zy+yy) := by grind

theorem difference (s n k mw u v : R)
    (a : k=n/12+3/4-5/8-(s*s/12+mw)-u+v) :
    n-s*s=12*(k-1/8+mw+u-v) := by grind

theorem height (p n m h l r b x s e : R) :
    (m+(2*p-1)*n/24-b*x)+(5/8+p/8-h-l)
     -(m+(2*p-1)*n/24+3*p/4+5*(1-p)/8-(b*s+h+e)-r)
     =e+r-l+b*(s-x) := by grind

theorem radial (n s k mw e l f r : R)
    (h : n-s*s=12*(k-1/8+mw+f))
    (u : -1-14*e≤mw) (v : mw≤1+14*e)
    (w : -600*l≤f) (y : f≤600*l)
    (a : 7*k≤100*r) (d : -7*k≤100*r) (he : 0≤e) :
    n-s*s≤7200*(e+l+r)+14 ∧ s*s-n≤7200*(e+l+r)+14 := by grind

theorem positiveRadius (x s : R) (h : 200000000000000≤x)
    (b : x*(x-s)≤200000000000000000) : 0<s := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (show 200000000000000≤x-s by grind) (show 0≤x by grind)
  grind

theorem rootStep (x s d : R) (pos : 0≤s) (hx : 0≤x)
    (a : x*x-s*s≤d) (c : s*s-x*x≤d) :
    x*(s-x)≤d ∧ x*(x-s)≤d := by
  have hd : 0≤d := by grind
  by_cases h : x≤s
  · have hh := OrderedRing.mul_le_mul_of_nonneg_left h hx
    have := OrderedRing.mul_le_mul_of_nonneg_left h pos
    grind
  · have hh := OrderedRing.mul_le_mul_of_nonneg_left (show s≤x by grind) hx
    have := OrderedRing.mul_le_mul_of_nonneg_left (show s≤x by grind) pos
    grind


theorem radialCost (x y b l : R) (a : x*y≤7200*l+14)
    (p : 0≤b) (q : b≤8/1000) (v : 0≤l) :
    x*(b*y)≤58*l+1 := by
  have g := OrderedRing.mul_le_mul_of_nonneg_left a p
  have j := OrderedRing.mul_le_mul_of_nonneg_right q v
  grind

theorem localize (x l b h : R) (g : x≥200000000000000)
    (u : l≤h+63/1000+b) (v : x*b≤58*l+1) (s : 0≤h) :
    l≤2*h+64/1000 := by
  have w := OrderedRing.mul_le_mul_of_nonneg_left u (show 0≤x by grind)
  apply Classical.byContradiction
  intro bad
  have j := OrderedRing.mul_le_mul_of_nonneg_right g (show 0≤l-h-63/1000 by grind)
  grind

theorem upper (d e l b x r : R) (z : 0≤e)
    (u : d=e+l-r+b) (v : r≤l)
    (a : x*(-b)≤58*(e+l)+1) (w : e+l≤64/1000) (g : 0≤x) :
    -5≤x*d := by
  have j := OrderedRing.mul_le_mul_of_nonneg_left (show b≤d by grind) g
  grind

theorem force (d e l b x r : R) (u : d=e+l-r+b)
    (a : x*(-b)≤58*(e+l)+1) (w : e+l≤127/1000)
    (g : x≥200000000000000) (y : d≤1/32) :
    e+l-r<32/1000 := by
  apply Classical.byContradiction
  intro bad
  have j := OrderedRing.mul_le_mul_of_nonneg_right g (show 0≤-b by grind)
  grind

theorem exactClass (e l r k : R) (h : 0≤e) (v : r≤l)
    (gap : l=r ∨ l≥r+7/200) (p : 0≤k) (q : k=0 ∨ k≥7/100)
    (a : e+l+k-r<32/1000) : l=r ∧ k=0 ∧ e<32/1000 := by grind

theorem peakRadius (mw x s : R) (a : x*x-s*s=12*(-1/8+mw+79/7))
    (u : -2≤mw) (v : mw≤2) : 0<x*x-s*s ∧ x*x-s*s<160 := by grind

theorem nearHeight (l e k : R) (h : e+7/200≤l) (v : 0≤e)
    (q : k≤1/32) (a : l≤k+1/1000) : False := by grind

theorem gapCount (x h : R) (zero : 0≤x)
    (t : x*(-h)≤5) (g : 200000000000000≤x) : -1/1000000000000<h := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_left (show 1/1000000000000≤-h by grind) zero
  grind

theorem separation (s t x : R) (p : x≥200000000000000)
    (a : 0≤x*(x-s))
    (d : x*(x-t)≤160) : s-t<1/1000000000000 := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1/1000000000000≤s-t by grind) (show 0≤x by grind)
  grind

theorem distance (a b c : R) (h : a≤32/1000) (u : b≤32/1000)
    (t : 0≤a+b+2*c) : a+b-2*c≤128/1000 := by grind

theorem distinct (s t x y : Int) (c : x=s+12*t) (d : y=s+12*t) : x=y := by omega

theorem topValue (a b : Int) (w : a≤b) (g : b<a+1) : b=a := by omega

/- Costs and surplus on the nine shifts of a near-peak side. -/
theorem shifted (w b j : Int) (h : w-b=j) :
    min ((w+b)/2) ((w+2*b)/3)=b+min (j/2) (j/3) := by
  rw [← h]
  exact floors w b

theorem balancedSurplus (w b j : Int) (a : w-b=j) :
    let d := if j≤0 then (-j)/2 else j/3
    let x := if j≤0 then w+d else w-2*d
    let y := if j≤0 then b-d else b+d
    min x y=b+min (j/2) (j/3) ∧
    x+y-2*min x y=(if j≤0 then (-j)%2 else j%3) := by
  dsimp
  split <;> omega

theorem peakWindow (p gap h r m : R) (u : gap*p≤h+r)
    (height : h≤1/32) (slack : r+1/32<(m+1)*p) (hp : 0≤p) :
    gap<m+1 := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_right (show m+1≤gap by grind) hp
  grind

theorem shiftCost {R : Type u} [Field R] (p j y u d : R) :
    (p-1/2)*j-y-(u-j/2+d) = p*j-d-y-u := by grind

/- Earlier sides in a fixed projected class. The two alternative packed
   pairs below have differences -j and 9-j, respectively. -/
def earlierValue (t j : Int) := (t + (if j ≥ 8 then 1 else 0))/2

def earlierGap (j : Int) := if j = 7 then 2 else (j + (if j ≥ 8 then 1 else 0))%2

theorem earlierBound (j t w b a c i : Int) (hj : j≥0) (par : t%2=j%2)
    (costs : 0≤a ∧ 0≤c ∧ 0≤i) (total : w+b≤t+1)
    (price : w+b=t+1 → w-b+j≥9) :
    let x := w+a-2*c-i
    let y := b-a+c
    min x y≤earlierValue t j ∧
      (earlierValue t j≤min x y → x+y≤2*earlierValue t j+earlierGap j) := by
  unfold earlierValue earlierGap
  dsimp only
  omega

theorem earlierAttain (j t : Int) (hj : j≥0) (par : t%2=j%2) :
    let w := (t-j)/2 + (if j≥7 then 5 else 0)
    let b := (t+j)/2 - (if j≥7 then 4 else 0)
    let d := max (b-w) 0 / 2
    min (w+d) (b-d)=earlierValue t j ∧ w+b=2*earlierValue t j+earlierGap j := by
  unfold earlierValue earlierGap
  dsimp only
  omega

theorem earlierPrice (x p : R) (bound : 42522410/10^8≤p) (hi : p≤1/2)
    (extra : 7/200≤(1/2-p)*x-1/2) : 7<x := by
  apply Classical.byContradiction
  intro neg
  have := OrderedRing.mul_le_mul_of_nonneg_left (show x≤7 by grind) (show 0≤1/2-p by grind)
  grind

theorem earlierParity (w b t j : Int) (h : w+b=t+1) (p : t%2=j%2) (a : 7<w-b+j) :
    9≤w-b+j := by omega

end Peaks
