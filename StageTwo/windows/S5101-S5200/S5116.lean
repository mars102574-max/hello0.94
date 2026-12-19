import Direct300.Schedule

namespace Direct300.S5116

def slice : Slice := ⟨18011382685, 18014742322, 59557619494, 59569263443, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209978 := by decide +kernel

def plan : Schedule 18011382685 18014742322 59557619494 59569263443 :=
  .leaf slice bounds.1

end Direct300.S5116
