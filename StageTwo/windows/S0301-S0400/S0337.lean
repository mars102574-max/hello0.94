import Direct300.Schedule

namespace Direct300.S0337

def slice : Slice := ⟨1352922716, 1356740704, 3916244986, 3927905254, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238625 := by decide +kernel

def plan : Schedule 1352922716 1356740704 3916244986 3927905254 :=
  .leaf slice bounds.1

end Direct300.S0337
