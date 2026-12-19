import Direct300.Schedule

namespace Direct300.S2299

def slice : Slice := ⟨8399455204, 8402937101, 26754417651, 26766062662, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217619 := by decide +kernel

def plan : Schedule 8399455204 8402937101 26754417651 26766062662 :=
  .leaf slice bounds.1

end Direct300.S2299
