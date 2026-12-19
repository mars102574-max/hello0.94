import Direct300.Schedule

namespace Direct300.S9175

def slice : Slice := ⟨31460065690, 31463341438, 106820410133, 106832054080, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204735 := by decide +kernel

def plan : Schedule 31460065690 31463341438 106820410133 106832054080 :=
  .leaf slice bounds.1

end Direct300.S9175
