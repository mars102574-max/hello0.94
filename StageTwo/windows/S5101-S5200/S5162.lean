import Direct300.Schedule

namespace Direct300.S5162

def slice : Slice := ⟨18165896309, 18169254629, 60093241167, 60104885118, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209895 := by decide +kernel

def plan : Schedule 18165896309 18169254629 60093241167 60104885118 :=
  .leaf slice bounds.1

end Direct300.S5162
