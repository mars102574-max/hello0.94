import Direct300.Schedule

namespace Direct300.S2352

def slice : Slice := ⟨8583901874, 8587380176, 27371603151, 27383248160, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217394 := by decide +kernel

def plan : Schedule 8583901874 8587380176 27371603151 27383248160 :=
  .leaf slice bounds.1

end Direct300.S2352
