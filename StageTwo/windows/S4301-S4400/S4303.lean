import Direct300.Schedule

namespace Direct300.S4303

def slice : Slice := ⟨15269857044, 15273242656, 50091016547, 50102661557, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211601 := by decide +kernel

def plan : Schedule 15269857044 15273242656 50091016547 50102661557 :=
  .leaf slice bounds.1

end Direct300.S4303
