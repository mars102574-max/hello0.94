import Direct300.Schedule

namespace Direct300.S7725

def slice : Slice := ⟨26693164204, 26696464230, 89936683492, 89948327444, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206252 := by decide +kernel

def plan : Schedule 26693164204 26696464230 89936683492 89948327444 :=
  .leaf slice bounds.1

end Direct300.S7725
