import Direct300.Schedule

namespace Direct300.S1950

def slice : Slice := ⟨7179827271, 7183335353, 22690309361, 22701954369, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219256 := by decide +kernel

def plan : Schedule 7179827271 7183335353 22690309361 22701954369 :=
  .leaf slice bounds.1

end Direct300.S1950
