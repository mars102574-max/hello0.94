import Direct300.Schedule

namespace Direct300.S0653

def slice : Slice := ⟨2535790655, 2539478762, 7593786668, 7605418638, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230507 := by decide +kernel

def plan : Schedule 2535790655 2539478762 7593786668 7605418638 :=
  .leaf slice bounds.1

end Direct300.S0653
