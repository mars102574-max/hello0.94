import Direct300.Schedule

namespace Direct300.S6082

def slice : Slice := ⟨21244215512, 21247549875, 70805674620, 70817318570, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208398 := by decide +kernel

def plan : Schedule 21244215512 21247549875 70805674620 70817318570 :=
  .leaf slice bounds.1

end Direct300.S6082
