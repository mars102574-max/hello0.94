import Direct300.Schedule

namespace Direct300.S0210

def slice : Slice := ⟨862683978, 866593467, 2435391169, 2447051434, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 244344 := by decide +kernel

def plan : Schedule 862683978 866593467 2435391169 2447051434 :=
  .leaf slice bounds.1

end Direct300.S0210
