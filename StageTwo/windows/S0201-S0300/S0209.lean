import Direct300.Schedule

namespace Direct300.S0209

def slice : Slice := ⟨858773543, 862683978, 2423730903, 2435391169, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 244403 := by decide +kernel

def plan : Schedule 858773543 862683978 2423730903 2435391169 :=
  .leaf slice bounds.1

end Direct300.S0209
