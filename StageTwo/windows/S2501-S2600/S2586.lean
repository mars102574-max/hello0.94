import Direct300.Schedule

namespace Direct300.S2586

def slice : Slice := ⟨9396060910, 9399524331, 30096535357, 30108180368, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216464 := by decide +kernel

def plan : Schedule 9396060910 9399524331 30096535357 30108180368 :=
  .leaf slice bounds.1

end Direct300.S2586
