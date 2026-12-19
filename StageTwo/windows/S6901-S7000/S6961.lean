import Direct300.Schedule

namespace Direct300.S6961

def slice : Slice := ⟨24166364629, 24169679523, 81040706148, 81052350099, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207181 := by decide +kernel

def plan : Schedule 24166364629 24169679523 81040706148 81052350099 :=
  .leaf slice bounds.1

end Direct300.S6961
