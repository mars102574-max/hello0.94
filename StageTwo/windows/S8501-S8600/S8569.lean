import Direct300.Schedule

namespace Direct300.S8569

def slice : Slice := ⟨29472083921, 29475369271, 99764176793, 99775820743, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205335 := by decide +kernel

def plan : Schedule 29472083921 29475369271 99764176793 99775820743 :=
  .leaf slice bounds.1

end Direct300.S8569
