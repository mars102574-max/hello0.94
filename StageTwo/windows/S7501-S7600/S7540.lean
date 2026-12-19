import Direct300.Schedule

namespace Direct300.S7540

def slice : Slice := ⟨26082340156, 26085643631, 87782552853, 87794196804, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206468 := by decide +kernel

def plan : Schedule 26082340156 26085643631 87782552853 87794196804 :=
  .leaf slice bounds.1

end Direct300.S7540
