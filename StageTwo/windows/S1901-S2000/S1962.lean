import Direct300.Schedule

namespace Direct300.S1962

def slice : Slice := ⟨7221918848, 7225425948, 22830049475, 22841694484, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219194 := by decide +kernel

def plan : Schedule 7221918848 7225425948 22830049475 22841694484 :=
  .leaf slice bounds.1

end Direct300.S1962
