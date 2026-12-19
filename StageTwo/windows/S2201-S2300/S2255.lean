import Direct300.Schedule

namespace Direct300.S2255

def slice : Slice := ⟨8246183279, 8249668229, 26242037236, 26253682245, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217810 := by decide +kernel

def plan : Schedule 8246183279 8249668229 26242037236 26253682245 :=
  .leaf slice bounds.1

end Direct300.S2255
