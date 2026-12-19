import Direct300.Schedule

namespace Direct300.S6169

def slice : Slice := ⟨21534216299, 21537548603, 71818698217, 71830342167, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208269 := by decide +kernel

def plan : Schedule 21534216299 21537548603 71818698217 71830342167 :=
  .leaf slice bounds.1

end Direct300.S6169
