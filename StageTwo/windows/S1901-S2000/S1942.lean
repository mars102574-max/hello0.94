import Direct300.Schedule

namespace Direct300.S1942

def slice : Slice := ⟨7151759649, 7155268390, 22597149284, 22608794293, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219297 := by decide +kernel

def plan : Schedule 7151759649 7155268390 22597149284 22608794293 :=
  .leaf slice bounds.1

end Direct300.S1942
