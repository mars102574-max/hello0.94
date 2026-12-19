import Direct300.Schedule

namespace Direct300.S1182

def slice : Slice := ⟨4456976011, 4460562119, 13747098597, 13758730567, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224132 := by decide +kernel

def plan : Schedule 4456976011 4460562119 13747098597 13758730567 :=
  .leaf slice bounds.1

end Direct300.S1182
