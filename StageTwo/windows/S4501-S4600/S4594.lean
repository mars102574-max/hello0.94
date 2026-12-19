import Direct300.Schedule

namespace Direct300.S4594

def slice : Slice := ⟨16253570821, 16256946374, 53479477905, 53491121852, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210973 := by decide +kernel

def plan : Schedule 16253570821 16256946374 53479477905 53491121852 :=
  .leaf slice bounds.1

end Direct300.S4594
