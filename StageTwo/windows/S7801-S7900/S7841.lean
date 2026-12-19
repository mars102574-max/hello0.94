import Direct300.Schedule

namespace Direct300.S7841

def slice : Slice := ⟨27075845058, 27079142966, 91287381626, 91299025576, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206120 := by decide +kernel

def plan : Schedule 27075845058 27079142966 91287381626 91299025576 :=
  .leaf slice bounds.1

end Direct300.S7841
