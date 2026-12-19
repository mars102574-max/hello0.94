import Direct300.Schedule

namespace Direct300.S1441

def slice : Slice := ⟨5382371490, 5385928702, 16762999563, 16774644573, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222326 := by decide +kernel

def plan : Schedule 5382371490 5385928702 16762999563 16774644573 :=
  .leaf slice bounds.1

end Direct300.S1441
