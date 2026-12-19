import Direct300.Schedule

namespace Direct300.S4275

def slice : Slice := ⟨15175045769, 15178432357, 49764956282, 49776601291, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211662 := by decide +kernel

def plan : Schedule 15175045769 15178432357 49764956282 49776601291 :=
  .leaf slice bounds.1

end Direct300.S4275
