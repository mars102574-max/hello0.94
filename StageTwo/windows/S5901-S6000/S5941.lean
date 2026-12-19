import Direct300.Schedule

namespace Direct300.S5941

def slice : Slice := ⟨20773829581, 20777167349, 69163877755, 69175521703, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208611 := by decide +kernel

def plan : Schedule 20773829581 20777167349 69163877755 69175521703 :=
  .leaf slice bounds.1

end Direct300.S5941
