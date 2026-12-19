import Direct300.Schedule

namespace Direct300.S0310

def slice : Slice := ⟨1249618491, 1253452323, 3601417798, 3613078063, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239615 := by decide +kernel

def plan : Schedule 1249618491 1253452323 3601417798 3613078063 :=
  .leaf slice bounds.1

end Direct300.S0310
