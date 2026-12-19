import Direct300.Schedule

namespace Direct300.S5957

def slice : Slice := ⟨20827230943, 20830568321, 69350180943, 69361824893, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208587 := by decide +kernel

def plan : Schedule 20827230943 20830568321 69350180943 69361824893 :=
  .leaf slice bounds.1

end Direct300.S5957
