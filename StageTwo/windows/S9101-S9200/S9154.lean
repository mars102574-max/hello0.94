import Direct300.Schedule

namespace Direct300.S9154

def slice : Slice := ⟨31391271439, 31394547509, 106575887193, 106587531144, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204755 := by decide +kernel

def plan : Schedule 31391271439 31394547509 106575887193 106587531144 :=
  .leaf slice bounds.1

end Direct300.S9154
