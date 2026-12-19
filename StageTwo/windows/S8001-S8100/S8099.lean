import Direct300.Schedule

namespace Direct300.S8099

def slice : Slice := ⟨27926112033, 27929405351, 94291520570, 94303164520, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205833 := by decide +kernel

def plan : Schedule 27926112033 27929405351 94291520570 94303164520 :=
  .leaf slice bounds.1

end Direct300.S8099
