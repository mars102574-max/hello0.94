import Direct300.Schedule

namespace Direct300.S1150

def slice : Slice := ⟨4342145071, 4345735776, 13374875570, 13386507540, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224420 := by decide +kernel

def plan : Schedule 4342145071 4345735776 13374875570 13386507540 :=
  .leaf slice bounds.1

end Direct300.S1150
