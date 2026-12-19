import Direct300.Schedule

namespace Direct300.S2335

def slice : Slice := ⟨8524760463, 8528239908, 27173637992, 27185283000, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217466 := by decide +kernel

def plan : Schedule 8524760463 8528239908 27173637992 27185283000 :=
  .leaf slice bounds.1

end Direct300.S2335
