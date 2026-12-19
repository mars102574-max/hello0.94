import Direct300.Schedule

namespace Direct300.S5873

def slice : Slice := ⟨20546803689, 20550143132, 68372089195, 68383733145, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208716 := by decide +kernel

def plan : Schedule 20546803689 20550143132 68372089195 68383733145 :=
  .leaf slice bounds.1

end Direct300.S5873
