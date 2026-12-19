import Direct300.Schedule

namespace Direct300.S2457

def slice : Slice := ⟨8948763585, 8952235019, 28594329141, 28605974152, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216965 := by decide +kernel

def plan : Schedule 8948763585 8952235019 28594329141 28605974152 :=
  .leaf slice bounds.1

end Direct300.S2457
