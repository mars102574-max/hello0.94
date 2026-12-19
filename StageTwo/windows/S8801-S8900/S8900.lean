import Direct300.Schedule

namespace Direct300.S8900

def slice : Slice := ⟨30558648913, 30561928931, 103618324044, 103629967995, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205002 := by decide +kernel

def plan : Schedule 30558648913 30561928931 103618324044 103629967995 :=
  .leaf slice bounds.1

end Direct300.S8900
