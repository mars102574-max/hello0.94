import Psi094.Tail.Count

namespace Psi094.Tail.Numbers
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def n2000 : Endpoint := ⟨2000, 1495, 1540, 12, 5⟩
theorem ok2000 : n2000.check = true := by decide +kernel
theorem count2000 : 1495 ≤ (positive 2000).card ∧ (positive 2000).card ≤ 1540 :=
  endpoint_count _ ok2000

def n1000000000 : Endpoint := ⟨1000000000, 2846548011, 2846548056, 15, 27⟩
theorem ok1000000000 : n1000000000.check = true := by decide +kernel
theorem count1000000000 : 2846548011 ≤ (positive 1000000000).card ∧ (positive 1000000000).card ≤ 2846548056 :=
  endpoint_count _ ok1000000000

def n10000000000 : Endpoint := ⟨10000000000, 32130158293, 32130158338, 47, 11⟩
theorem ok10000000000 : n10000000000.check = true := by decide +kernel
theorem count10000000000 : 32130158293 ≤ (positive 10000000000).card ∧ (positive 10000000000).card ≤ 32130158338 :=
  endpoint_count _ ok10000000000

def n15000000000 : Endpoint := ⟨15000000000, 49163214093, 49163214138, 45, 13⟩
theorem ok15000000000 : n15000000000.check = true := by decide +kernel
theorem count15000000000 : 49163214093 ≤ (positive 15000000000).card ∧ (positive 15000000000).card ≤ 49163214138 :=
  endpoint_count _ ok15000000000

def n20000000000 : Endpoint := ⟨20000000000, 66466672609, 66466672654, 49, 11⟩
theorem ok20000000000 : n20000000000.check = true := by decide +kernel
theorem count20000000000 : 66466672609 ≤ (positive 20000000000).card ∧ (positive 20000000000).card ≤ 66466672654 :=
  endpoint_count _ ok20000000000

def n30000000000 : Endpoint := ⟨30000000000, 101635962210, 101635962255, 47, 13⟩
theorem ok30000000000 : n30000000000.check = true := by decide +kernel
theorem count30000000000 : 101635962210 ≤ (positive 30000000000).card ∧ (positive 30000000000).card ≤ 101635962255 :=
  endpoint_count _ ok30000000000

def n31500000000 : Endpoint := ⟨31500000000, 106962363989, 106962364034, 63, 3⟩
theorem ok31500000000 : n31500000000.check = true := by decide +kernel
theorem count31500000000 : 106962363989 ≤ (positive 31500000000).card ∧ (positive 31500000000).card ≤ 106962364034 :=
  endpoint_count _ ok31500000000

def n34100000000 : Endpoint := ⟨34100000000, 116221432609, 116221432654, 3, 41⟩
theorem ok34100000000 : n34100000000.check = true := by decide +kernel
theorem count34100000000 : 116221432609 ≤ (positive 34100000000).card ∧ (positive 34100000000).card ≤ 116221432654 :=
  endpoint_count _ ok34100000000

def n35000000000 : Endpoint := ⟨35000000000, 119433973742, 119433973787, 11, 36⟩
theorem ok35000000000 : n35000000000.check = true := by decide +kernel
theorem count35000000000 : 119433973742 ≤ (positive 35000000000).card ∧ (positive 35000000000).card ≤ 119433973787 :=
  endpoint_count _ ok35000000000

def n36500000000 : Endpoint := ⟨36500000000, 124796349172, 124796349217, 65, 2⟩
theorem ok36500000000 : n36500000000.check = true := by decide +kernel
theorem count36500000000 : 124796349172 ≤ (positive 36500000000).card ∧ (positive 36500000000).card ≤ 124796349217 :=
  endpoint_count _ ok36500000000

def n37500000000 : Endpoint := ⟨37500000000, 128376742738, 128376742783, 54, 9⟩
theorem ok37500000000 : n37500000000.check = true := by decide +kernel
theorem count37500000000 : 128376742738 ≤ (positive 37500000000).card ∧ (positive 37500000000).card ≤ 128376742783 :=
  endpoint_count _ ok37500000000

theorem span10000000000_15000000000 : 17033055755 ≤ (strip 10000000000 15000000000).card ∧ (strip 10000000000 15000000000).card ≤ 17033055845 :=
  strip_count (u := n10000000000) (v := n15000000000) (by decide : n10000000000.t ≤ n15000000000.t) ok10000000000 ok15000000000
#print axioms span10000000000_15000000000

theorem span2000_36500000000 : 124796347632 ≤ (strip 2000 36500000000).card ∧ (strip 2000 36500000000).card ≤ 124796347722 :=
  strip_count (u := n2000) (v := n36500000000) (by decide : n2000.t ≤ n36500000000.t) ok2000 ok36500000000
#print axioms span2000_36500000000

theorem span2000_34100000000 : 116221431069 ≤ (strip 2000 34100000000).card ∧ (strip 2000 34100000000).card ≤ 116221431159 :=
  strip_count (u := n2000) (v := n34100000000) (by decide : n2000.t ≤ n34100000000.t) ok2000 ok34100000000
#print axioms span2000_34100000000

end Psi094.Tail.Numbers
