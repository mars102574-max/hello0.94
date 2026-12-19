import Direct300.Schedule

namespace Direct300.S4449

def slice : Slice := ⟨15763769218, 15767149544, 51791105239, 51802749191, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211271 := by decide +kernel

def plan : Schedule 15763769218 15767149544 51791105239 51802749191 :=
  .leaf slice bounds.1

end Direct300.S4449
