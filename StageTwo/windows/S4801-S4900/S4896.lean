import Direct300.Schedule

namespace Direct300.S4896

def slice : Slice := ⟨17271551832, 17274917952, 56995950623, 57007594573, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210383 := by decide +kernel

def plan : Schedule 17271551832 17274917952 56995950623 57007594573 :=
  .leaf slice bounds.1

end Direct300.S4896
