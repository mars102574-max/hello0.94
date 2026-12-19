import Direct300.Schedule

namespace Direct300.S2742

def slice : Slice := ⟨9935639523, 9939093815, 31913156829, 31924801837, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215894 := by decide +kernel

def plan : Schedule 9935639523 9939093815 31913156829 31924801837 :=
  .leaf slice bounds.1

end Direct300.S2742
