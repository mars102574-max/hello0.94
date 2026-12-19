import Direct300.Schedule

namespace Direct300.S4878

def slice : Slice := ⟨17210956506, 17214323170, 56786359538, 56798003486, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210417 := by decide +kernel

def plan : Schedule 17210956506 17214323170 56786359538 56798003486 :=
  .leaf slice bounds.1

end Direct300.S4878
