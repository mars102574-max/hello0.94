import Direct300.Schedule

namespace Direct300.S7151

def slice : Slice := ⟨24795828118, 24799139155, 83253056534, 83264700486, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206940 := by decide +kernel

def plan : Schedule 24795828118 24799139155 83253056534 83264700486 :=
  .leaf slice bounds.1

end Direct300.S7151
