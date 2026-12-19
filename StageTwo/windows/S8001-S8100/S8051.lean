import Direct300.Schedule

namespace Direct300.S8051

def slice : Slice := ⟨27768012166, 27771306326, 93732610999, 93744254949, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205885 := by decide +kernel

def plan : Schedule 27768012166 27771306326 93732610999 93744254949 :=
  .leaf slice bounds.1

end Direct300.S8051
