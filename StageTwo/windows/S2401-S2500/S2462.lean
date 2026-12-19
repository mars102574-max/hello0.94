import Direct300.Schedule

namespace Direct300.S2462

def slice : Slice := ⟨8966120116, 8969591231, 28652554189, 28664199198, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216945 := by decide +kernel

def plan : Schedule 8966120116 8969591231 28652554189 28664199198 :=
  .leaf slice bounds.1

end Direct300.S2462
