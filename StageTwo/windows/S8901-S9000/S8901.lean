import Direct300.Schedule

namespace Direct300.S8901

def slice : Slice := ⟨30561928931, 30565208933, 103629967995, 103641611944, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205001 := by decide +kernel

def plan : Schedule 30561928931 30565208933 103629967995 103641611944 :=
  .leaf slice bounds.1

end Direct300.S8901
