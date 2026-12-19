import Direct300.Schedule

namespace Direct300.S0272

def slice : Slice := ⟨1103455289, 1107314197, 3158327680, 3169987946, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 241182 := by decide +kernel

def plan : Schedule 1103455289 1107314197 3158327680 3169987946 :=
  .leaf slice bounds.1

end Direct300.S0272
