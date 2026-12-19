import Direct300.Schedule

namespace Direct300.S2458

def slice : Slice := ⟨8952235019, 8955706389, 28605974152, 28617619161, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216961 := by decide +kernel

def plan : Schedule 8952235019 8955706389 28605974152 28617619161 :=
  .leaf slice bounds.1

end Direct300.S2458
