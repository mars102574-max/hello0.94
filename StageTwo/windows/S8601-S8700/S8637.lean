import Direct300.Schedule

namespace Direct300.S8637

def slice : Slice := ⟨29695450367, 29698734604, 100555965350, 100567609301, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205265 := by decide +kernel

def plan : Schedule 29695450367 29698734604 100555965350 100567609301 :=
  .leaf slice bounds.1

end Direct300.S8637
