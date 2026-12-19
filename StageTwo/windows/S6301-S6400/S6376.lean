import Direct300.Schedule

namespace Direct300.S6376

def slice : Slice := ⟨22223508399, 22226835928, 74228995744, 74240639694, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207971 := by decide +kernel

def plan : Schedule 22223508399 22226835928 74228995744 74240639694 :=
  .leaf slice bounds.1

end Direct300.S6376
