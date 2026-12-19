import Direct300.Schedule

namespace Direct300.S0299

def slice : Slice := ⟨1207405212, 1211245940, 3473154869, 3484815136, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 240046 := by decide +kernel

def plan : Schedule 1207405212 1211245940 3473154869 3484815136 :=
  .leaf slice bounds.1

end Direct300.S0299
