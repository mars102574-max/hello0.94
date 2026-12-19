import Direct300.Schedule

namespace Direct300.S5942

def slice : Slice := ⟨20777167349, 20780505093, 69175521703, 69187165652, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208609 := by decide +kernel

def plan : Schedule 20777167349 20780505093 69175521703 69187165652 :=
  .leaf slice bounds.1

end Direct300.S5942
