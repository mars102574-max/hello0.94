import Direct300.Schedule

namespace Direct300.S2370

def slice : Slice := ⟨8646501088, 8649978190, 27581213319, 27592858332, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217319 := by decide +kernel

def plan : Schedule 8646501088 8649978190 27581213319 27592858332 :=
  .leaf slice bounds.1

end Direct300.S2370
