/- Generated certificate summaries and source arithmetic contracts.
   Values are preserved from the validated source snapshot. -/

namespace QecReproduction.GeneratedFromCertificates

structure CertificateSummary where
  name : String
  schema : String
  n : Nat
  k : Nat
  rank : Nat
  distanceClaim : Nat
  generatorCount : Nat
  hxCount : Nat
  hzCount : Nat
  stabilizerCount : Nat
  gaugeCount : Nat
  logicalPairCount : Nat
  hasDecoder : Bool
  sourceSha256 : String

def certificateSummaries : List CertificateSummary := [
  -- 3d_toric_3 (qec.certificate/v1)
  { name := "3d_toric_3", schema := "qec.certificate/v1", n := 81, k := 3, rank := 78, distanceClaim := 3, generatorCount := 108, hxCount := 27, hzCount := 81, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 3, hasDecoder := true, sourceSha256 := "e8f526f1c56d60af838e9845f138e9f28514975b3b346025659a94aa9f192752" },
  -- bb3x3 (qec.certificate/v1)
  { name := "bb3x3", schema := "qec.certificate/v1", n := 18, k := 2, rank := 16, distanceClaim := 3, generatorCount := 18, hxCount := 9, hzCount := 9, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "5b79f8f0abcb7cea6664f14767c9f1385f18d8c75183466d619d59a871ac09e2" },
  -- bb3x4 (qec.certificate/v1)
  { name := "bb3x4", schema := "qec.certificate/v1", n := 24, k := 2, rank := 22, distanceClaim := 3, generatorCount := 24, hxCount := 12, hzCount := 12, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "56c0d4b53253ca73e113e77fb1856b9bdafbd300baef5593c0a4b2fb4aa1adc0" },
  -- bb4x4 (qec.certificate/v1)
  { name := "bb4x4", schema := "qec.certificate/v1", n := 32, k := 2, rank := 30, distanceClaim := 4, generatorCount := 32, hxCount := 16, hzCount := 16, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "44c4cab82b15f81423ef36d0567bf02f6ae49dc4478ff2888c94bc20c6db2a7b" },
  -- bb6x6 (qec.certificate/v1)
  { name := "bb6x6", schema := "qec.certificate/v1", n := 72, k := 12, rank := 60, distanceClaim := 6, generatorCount := 72, hxCount := 36, hzCount := 36, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "b055aed978177f75121eaeaf4cdc33730469e4dd5ed8a842634dc613917503ed" },
  -- heavy_hex_d3 (qec.subsystem_certificate/v1)
  { name := "heavy_hex_d3", schema := "qec.subsystem_certificate/v1", n := 9, k := 1, rank := 6, distanceClaim := 3, generatorCount := 0, hxCount := 0, hzCount := 0, stabilizerCount := 6, gaugeCount := 10, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "8feb2ca93e146de90571a420c42187066ef4c0aff91b3a38b4c96a4393cb1615" },
  -- heavy_hex_d5 (qec.subsystem_certificate/v1)
  { name := "heavy_hex_d5", schema := "qec.subsystem_certificate/v1", n := 25, k := 1, rank := 16, distanceClaim := 5, generatorCount := 0, hxCount := 0, hzCount := 0, stabilizerCount := 16, gaugeCount := 32, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "51c1109baa33713d2e0ad1fa492ae44465edcd5a1f6aed152bd8c14500a38888" },
  -- heavy_hex_surface_3 (qec.certificate/v1)
  { name := "heavy_hex_surface_3", schema := "qec.certificate/v1", n := 9, k := 1, rank := 8, distanceClaim := 3, generatorCount := 8, hxCount := 4, hzCount := 4, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "fee186dc05765e2009278643bcfea86e41c21c6d083aed2cd53083f3a3552cbf" },
  -- hgp_rep2 (qec.certificate/v1)
  { name := "hgp_rep2", schema := "qec.certificate/v1", n := 5, k := 1, rank := 4, distanceClaim := 2, generatorCount := 4, hxCount := 2, hzCount := 2, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := false, sourceSha256 := "dc754afdd13361d00b9d786c57f9fd73ac1dbce16567956fffcf480ee7e7eb7d" },
  -- hgp_rep3 (qec.certificate/v1)
  { name := "hgp_rep3", schema := "qec.certificate/v1", n := 10, k := 4, rank := 6, distanceClaim := 2, generatorCount := 6, hxCount := 3, hzCount := 3, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 4, hasDecoder := false, sourceSha256 := "c4d4d759c04181282cd06b8cfebf8099d771cc8889f82458b75df6ac86c1fcba" },
  -- reed_muller_15 (qec.certificate/v1)
  { name := "reed_muller_15", schema := "qec.certificate/v1", n := 15, k := 1, rank := 14, distanceClaim := 3, generatorCount := 14, hxCount := 4, hzCount := 10, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "28215aa05a4219233c1b4a37eff22e232a736aa178c838005a3027909fc1ffff" },
  -- repetition3 (qec.certificate/v1)
  { name := "repetition3", schema := "qec.certificate/v1", n := 3, k := 1, rank := 2, distanceClaim := 1, generatorCount := 2, hxCount := 0, hzCount := 2, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "823473e23aa3e1ba61e7d5d4973ad3b9c69ba03d2703db161c15f8cd2362ef44" },
  -- rotated_surface_3 (qec.certificate/v1)
  { name := "rotated_surface_3", schema := "qec.certificate/v1", n := 9, k := 1, rank := 8, distanceClaim := 3, generatorCount := 8, hxCount := 4, hzCount := 4, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "ebc3eca5390e998c33ed6da7d8930761c2f1797eaf74318945ecfd11f4346ff0" },
  -- rotated_surface_5 (qec.certificate/v1)
  { name := "rotated_surface_5", schema := "qec.certificate/v1", n := 25, k := 1, rank := 24, distanceClaim := 5, generatorCount := 24, hxCount := 12, hzCount := 12, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "f63e3a1d69971cad9d2e2e1e68ab36869f87d00aed8991212b9793604148e126" },
  -- rotated_surface_7 (qec.certificate/v1)
  { name := "rotated_surface_7", schema := "qec.certificate/v1", n := 49, k := 1, rank := 48, distanceClaim := 7, generatorCount := 48, hxCount := 24, hzCount := 24, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "2a68651d4355bdf3ddf1f1c5124843276b248b7bd2d2bbae0be8fb4ed7eaea87" },
  -- steane (qec.certificate/v1)
  { name := "steane", schema := "qec.certificate/v1", n := 7, k := 1, rank := 6, distanceClaim := 3, generatorCount := 6, hxCount := 3, hzCount := 3, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "e9da02a6d1669743769cd41411962a3cd69c15271889a7117d83a64d185c65bb" },
  -- tesseract (qec.subsystem_certificate/v1)
  { name := "tesseract", schema := "qec.subsystem_certificate/v1", n := 16, k := 4, rank := 10, distanceClaim := 4, generatorCount := 0, hxCount := 0, hzCount := 0, stabilizerCount := 10, gaugeCount := 4, logicalPairCount := 4, hasDecoder := true, sourceSha256 := "a476833b191d0b98bb9b051ba0d1b49a9c283f55fe02494eb17e94f6859b75c4" },
  -- toric3 (qec.certificate/v1)
  { name := "toric3", schema := "qec.certificate/v1", n := 18, k := 2, rank := 16, distanceClaim := 3, generatorCount := 18, hxCount := 9, hzCount := 9, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "50d51cd3dd94684236f07769c81abcd71597599562c81e2a4513a8312194e2f0" },
  -- toric5 (qec.certificate/v1)
  { name := "toric5", schema := "qec.certificate/v1", n := 50, k := 2, rank := 48, distanceClaim := 5, generatorCount := 50, hxCount := 25, hzCount := 25, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "5af2846d061f0cb3d061150edbf52ed0d18d5994639f9df1b926ca3696676eef" },
  -- toric7 (qec.certificate/v1)
  { name := "toric7", schema := "qec.certificate/v1", n := 98, k := 2, rank := 96, distanceClaim := 7, generatorCount := 98, hxCount := 49, hzCount := 49, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "ea7d2538842b30662348f8fe325e3517db8c267b3b4493d0647fe5cb81cc9d82" },
  -- triangular_color_3 (qec.certificate/v1)
  { name := "triangular_color_3", schema := "qec.certificate/v1", n := 7, k := 1, rank := 6, distanceClaim := 3, generatorCount := 6, hxCount := 3, hzCount := 3, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "0b743de6beb97c3f74eeea15522f6c38cccb095e4ceec9cbb9c84e5ddb865fe1" },
  -- triangular_color_5 (qec.certificate/v1)
  { name := "triangular_color_5", schema := "qec.certificate/v1", n := 19, k := 1, rank := 18, distanceClaim := 5, generatorCount := 18, hxCount := 9, hzCount := 9, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "4a15c0e03c6c8fcfab942cc735071b3794d6aebe166b6b78be56076fb00a4bdc" },
  -- triangular_color_7 (qec.certificate/v1)
  { name := "triangular_color_7", schema := "qec.certificate/v1", n := 37, k := 1, rank := 36, distanceClaim := 7, generatorCount := 36, hxCount := 18, hzCount := 18, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "ecb9f8f2a022ef2ee40deaba99d20a1860947fb16704962d92ecf5dccbfb2f1d" },
  -- unrotated_surface_3 (qec.certificate/v1)
  { name := "unrotated_surface_3", schema := "qec.certificate/v1", n := 13, k := 1, rank := 12, distanceClaim := 3, generatorCount := 12, hxCount := 6, hzCount := 6, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "26176a564e337413a6fc58ff1e22b9f77a857970888d96c34f49724dcd08d5c4" },
  -- zxxz_surface_3 (qec.certificate/v1)
  { name := "zxxz_surface_3", schema := "qec.certificate/v1", n := 9, k := 1, rank := 8, distanceClaim := 3, generatorCount := 8, hxCount := 0, hzCount := 0, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "9bf2b753d3948e7a6048fd36cf080e4b2393850ad060d9f69ca7edd8203e5dae" },
]

def certificateCount : Nat := certificateSummaries.length
/-- Source contract for `QecReproduction.GeneratedFromCertificates.certificateCount_eq` with the stated hypotheses. -/
theorem certificateCount_eq : certificateCount = 25 := by decide

-- All metadata and count facts below are finite reductions on the
-- certificate-derived records.  Rank is the CSS generator rank for
-- qec.certificate/v1 and stabilizer_rank for subsystem certificates.

def cert_3d_toric_3Summary : CertificateSummary := { name := "3d_toric_3", schema := "qec.certificate/v1", n := 81, k := 3, rank := 78, distanceClaim := 3, generatorCount := 108, hxCount := 27, hzCount := 81, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 3, hasDecoder := true, sourceSha256 := "e8f526f1c56d60af838e9845f138e9f28514975b3b346025659a94aa9f192752" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.cert_3d_toric_3_n_pos` with the stated hypotheses. -/
theorem cert_3d_toric_3_n_pos : 0 < cert_3d_toric_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.cert_3d_toric_3_k_le_n` with the stated hypotheses. -/
theorem cert_3d_toric_3_k_le_n : cert_3d_toric_3Summary.k ≤ cert_3d_toric_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.cert_3d_toric_3_distance_pos` with the stated hypotheses. -/
theorem cert_3d_toric_3_distance_pos : 0 < cert_3d_toric_3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.cert_3d_toric_3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem cert_3d_toric_3_rank_plus_k_le_n : cert_3d_toric_3Summary.rank + cert_3d_toric_3Summary.k ≤ cert_3d_toric_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.cert_3d_toric_3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem cert_3d_toric_3_rank_plus_k_eq_n : cert_3d_toric_3Summary.rank + cert_3d_toric_3Summary.k = cert_3d_toric_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.cert_3d_toric_3_generator_count_pos` with the stated hypotheses. -/
theorem cert_3d_toric_3_generator_count_pos : 0 < cert_3d_toric_3Summary.generatorCount := by decide

def bb3x3Summary : CertificateSummary := { name := "bb3x3", schema := "qec.certificate/v1", n := 18, k := 2, rank := 16, distanceClaim := 3, generatorCount := 18, hxCount := 9, hzCount := 9, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "5b79f8f0abcb7cea6664f14767c9f1385f18d8c75183466d619d59a871ac09e2" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x3_n_pos` with the stated hypotheses. -/
theorem bb3x3_n_pos : 0 < bb3x3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x3_k_le_n` with the stated hypotheses. -/
theorem bb3x3_k_le_n : bb3x3Summary.k ≤ bb3x3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x3_distance_pos` with the stated hypotheses. -/
theorem bb3x3_distance_pos : 0 < bb3x3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem bb3x3_rank_plus_k_le_n : bb3x3Summary.rank + bb3x3Summary.k ≤ bb3x3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem bb3x3_rank_plus_k_eq_n : bb3x3Summary.rank + bb3x3Summary.k = bb3x3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x3_generator_count_pos` with the stated hypotheses. -/
theorem bb3x3_generator_count_pos : 0 < bb3x3Summary.generatorCount := by decide

def bb3x4Summary : CertificateSummary := { name := "bb3x4", schema := "qec.certificate/v1", n := 24, k := 2, rank := 22, distanceClaim := 3, generatorCount := 24, hxCount := 12, hzCount := 12, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "56c0d4b53253ca73e113e77fb1856b9bdafbd300baef5593c0a4b2fb4aa1adc0" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x4_n_pos` with the stated hypotheses. -/
theorem bb3x4_n_pos : 0 < bb3x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x4_k_le_n` with the stated hypotheses. -/
theorem bb3x4_k_le_n : bb3x4Summary.k ≤ bb3x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x4_distance_pos` with the stated hypotheses. -/
theorem bb3x4_distance_pos : 0 < bb3x4Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x4_rank_plus_k_le_n` with the stated hypotheses. -/
theorem bb3x4_rank_plus_k_le_n : bb3x4Summary.rank + bb3x4Summary.k ≤ bb3x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x4_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem bb3x4_rank_plus_k_eq_n : bb3x4Summary.rank + bb3x4Summary.k = bb3x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb3x4_generator_count_pos` with the stated hypotheses. -/
theorem bb3x4_generator_count_pos : 0 < bb3x4Summary.generatorCount := by decide

def bb4x4Summary : CertificateSummary := { name := "bb4x4", schema := "qec.certificate/v1", n := 32, k := 2, rank := 30, distanceClaim := 4, generatorCount := 32, hxCount := 16, hzCount := 16, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "44c4cab82b15f81423ef36d0567bf02f6ae49dc4478ff2888c94bc20c6db2a7b" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb4x4_n_pos` with the stated hypotheses. -/
theorem bb4x4_n_pos : 0 < bb4x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb4x4_k_le_n` with the stated hypotheses. -/
theorem bb4x4_k_le_n : bb4x4Summary.k ≤ bb4x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb4x4_distance_pos` with the stated hypotheses. -/
theorem bb4x4_distance_pos : 0 < bb4x4Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb4x4_rank_plus_k_le_n` with the stated hypotheses. -/
theorem bb4x4_rank_plus_k_le_n : bb4x4Summary.rank + bb4x4Summary.k ≤ bb4x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb4x4_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem bb4x4_rank_plus_k_eq_n : bb4x4Summary.rank + bb4x4Summary.k = bb4x4Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb4x4_generator_count_pos` with the stated hypotheses. -/
theorem bb4x4_generator_count_pos : 0 < bb4x4Summary.generatorCount := by decide

def bb6x6Summary : CertificateSummary := { name := "bb6x6", schema := "qec.certificate/v1", n := 72, k := 12, rank := 60, distanceClaim := 6, generatorCount := 72, hxCount := 36, hzCount := 36, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "b055aed978177f75121eaeaf4cdc33730469e4dd5ed8a842634dc613917503ed" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb6x6_n_pos` with the stated hypotheses. -/
theorem bb6x6_n_pos : 0 < bb6x6Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb6x6_k_le_n` with the stated hypotheses. -/
theorem bb6x6_k_le_n : bb6x6Summary.k ≤ bb6x6Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb6x6_distance_pos` with the stated hypotheses. -/
theorem bb6x6_distance_pos : 0 < bb6x6Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb6x6_rank_plus_k_le_n` with the stated hypotheses. -/
theorem bb6x6_rank_plus_k_le_n : bb6x6Summary.rank + bb6x6Summary.k ≤ bb6x6Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb6x6_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem bb6x6_rank_plus_k_eq_n : bb6x6Summary.rank + bb6x6Summary.k = bb6x6Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.bb6x6_generator_count_pos` with the stated hypotheses. -/
theorem bb6x6_generator_count_pos : 0 < bb6x6Summary.generatorCount := by decide

def heavy_hex_d3Summary : CertificateSummary := { name := "heavy_hex_d3", schema := "qec.subsystem_certificate/v1", n := 9, k := 1, rank := 6, distanceClaim := 3, generatorCount := 0, hxCount := 0, hzCount := 0, stabilizerCount := 6, gaugeCount := 10, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "8feb2ca93e146de90571a420c42187066ef4c0aff91b3a38b4c96a4393cb1615" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d3_n_pos` with the stated hypotheses. -/
theorem heavy_hex_d3_n_pos : 0 < heavy_hex_d3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d3_k_le_n` with the stated hypotheses. -/
theorem heavy_hex_d3_k_le_n : heavy_hex_d3Summary.k ≤ heavy_hex_d3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d3_distance_pos` with the stated hypotheses. -/
theorem heavy_hex_d3_distance_pos : 0 < heavy_hex_d3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem heavy_hex_d3_rank_plus_k_le_n : heavy_hex_d3Summary.rank + heavy_hex_d3Summary.k ≤ heavy_hex_d3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d3_subsystem_counts` with the stated hypotheses. -/
theorem heavy_hex_d3_subsystem_counts : heavy_hex_d3Summary.stabilizerCount + heavy_hex_d3Summary.gaugeCount = 16 := by decide

def heavy_hex_d5Summary : CertificateSummary := { name := "heavy_hex_d5", schema := "qec.subsystem_certificate/v1", n := 25, k := 1, rank := 16, distanceClaim := 5, generatorCount := 0, hxCount := 0, hzCount := 0, stabilizerCount := 16, gaugeCount := 32, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "51c1109baa33713d2e0ad1fa492ae44465edcd5a1f6aed152bd8c14500a38888" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d5_n_pos` with the stated hypotheses. -/
theorem heavy_hex_d5_n_pos : 0 < heavy_hex_d5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d5_k_le_n` with the stated hypotheses. -/
theorem heavy_hex_d5_k_le_n : heavy_hex_d5Summary.k ≤ heavy_hex_d5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d5_distance_pos` with the stated hypotheses. -/
theorem heavy_hex_d5_distance_pos : 0 < heavy_hex_d5Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d5_rank_plus_k_le_n` with the stated hypotheses. -/
theorem heavy_hex_d5_rank_plus_k_le_n : heavy_hex_d5Summary.rank + heavy_hex_d5Summary.k ≤ heavy_hex_d5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_d5_subsystem_counts` with the stated hypotheses. -/
theorem heavy_hex_d5_subsystem_counts : heavy_hex_d5Summary.stabilizerCount + heavy_hex_d5Summary.gaugeCount = 48 := by decide

def heavy_hex_surface_3Summary : CertificateSummary := { name := "heavy_hex_surface_3", schema := "qec.certificate/v1", n := 9, k := 1, rank := 8, distanceClaim := 3, generatorCount := 8, hxCount := 4, hzCount := 4, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "fee186dc05765e2009278643bcfea86e41c21c6d083aed2cd53083f3a3552cbf" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_surface_3_n_pos` with the stated hypotheses. -/
theorem heavy_hex_surface_3_n_pos : 0 < heavy_hex_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_surface_3_k_le_n` with the stated hypotheses. -/
theorem heavy_hex_surface_3_k_le_n : heavy_hex_surface_3Summary.k ≤ heavy_hex_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_surface_3_distance_pos` with the stated hypotheses. -/
theorem heavy_hex_surface_3_distance_pos : 0 < heavy_hex_surface_3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_surface_3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem heavy_hex_surface_3_rank_plus_k_le_n : heavy_hex_surface_3Summary.rank + heavy_hex_surface_3Summary.k ≤ heavy_hex_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_surface_3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem heavy_hex_surface_3_rank_plus_k_eq_n : heavy_hex_surface_3Summary.rank + heavy_hex_surface_3Summary.k = heavy_hex_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.heavy_hex_surface_3_generator_count_pos` with the stated hypotheses. -/
theorem heavy_hex_surface_3_generator_count_pos : 0 < heavy_hex_surface_3Summary.generatorCount := by decide

def hgp_rep2Summary : CertificateSummary := { name := "hgp_rep2", schema := "qec.certificate/v1", n := 5, k := 1, rank := 4, distanceClaim := 2, generatorCount := 4, hxCount := 2, hzCount := 2, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := false, sourceSha256 := "dc754afdd13361d00b9d786c57f9fd73ac1dbce16567956fffcf480ee7e7eb7d" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep2_n_pos` with the stated hypotheses. -/
theorem hgp_rep2_n_pos : 0 < hgp_rep2Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep2_k_le_n` with the stated hypotheses. -/
theorem hgp_rep2_k_le_n : hgp_rep2Summary.k ≤ hgp_rep2Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep2_distance_pos` with the stated hypotheses. -/
theorem hgp_rep2_distance_pos : 0 < hgp_rep2Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep2_rank_plus_k_le_n` with the stated hypotheses. -/
theorem hgp_rep2_rank_plus_k_le_n : hgp_rep2Summary.rank + hgp_rep2Summary.k ≤ hgp_rep2Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep2_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem hgp_rep2_rank_plus_k_eq_n : hgp_rep2Summary.rank + hgp_rep2Summary.k = hgp_rep2Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep2_generator_count_pos` with the stated hypotheses. -/
theorem hgp_rep2_generator_count_pos : 0 < hgp_rep2Summary.generatorCount := by decide

def hgp_rep3Summary : CertificateSummary := { name := "hgp_rep3", schema := "qec.certificate/v1", n := 10, k := 4, rank := 6, distanceClaim := 2, generatorCount := 6, hxCount := 3, hzCount := 3, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 4, hasDecoder := false, sourceSha256 := "c4d4d759c04181282cd06b8cfebf8099d771cc8889f82458b75df6ac86c1fcba" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep3_n_pos` with the stated hypotheses. -/
theorem hgp_rep3_n_pos : 0 < hgp_rep3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep3_k_le_n` with the stated hypotheses. -/
theorem hgp_rep3_k_le_n : hgp_rep3Summary.k ≤ hgp_rep3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep3_distance_pos` with the stated hypotheses. -/
theorem hgp_rep3_distance_pos : 0 < hgp_rep3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem hgp_rep3_rank_plus_k_le_n : hgp_rep3Summary.rank + hgp_rep3Summary.k ≤ hgp_rep3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem hgp_rep3_rank_plus_k_eq_n : hgp_rep3Summary.rank + hgp_rep3Summary.k = hgp_rep3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.hgp_rep3_generator_count_pos` with the stated hypotheses. -/
theorem hgp_rep3_generator_count_pos : 0 < hgp_rep3Summary.generatorCount := by decide

def reed_muller_15Summary : CertificateSummary := { name := "reed_muller_15", schema := "qec.certificate/v1", n := 15, k := 1, rank := 14, distanceClaim := 3, generatorCount := 14, hxCount := 4, hzCount := 10, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "28215aa05a4219233c1b4a37eff22e232a736aa178c838005a3027909fc1ffff" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.reed_muller_15_n_pos` with the stated hypotheses. -/
theorem reed_muller_15_n_pos : 0 < reed_muller_15Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.reed_muller_15_k_le_n` with the stated hypotheses. -/
theorem reed_muller_15_k_le_n : reed_muller_15Summary.k ≤ reed_muller_15Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.reed_muller_15_distance_pos` with the stated hypotheses. -/
theorem reed_muller_15_distance_pos : 0 < reed_muller_15Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.reed_muller_15_rank_plus_k_le_n` with the stated hypotheses. -/
theorem reed_muller_15_rank_plus_k_le_n : reed_muller_15Summary.rank + reed_muller_15Summary.k ≤ reed_muller_15Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.reed_muller_15_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem reed_muller_15_rank_plus_k_eq_n : reed_muller_15Summary.rank + reed_muller_15Summary.k = reed_muller_15Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.reed_muller_15_generator_count_pos` with the stated hypotheses. -/
theorem reed_muller_15_generator_count_pos : 0 < reed_muller_15Summary.generatorCount := by decide

def repetition3Summary : CertificateSummary := { name := "repetition3", schema := "qec.certificate/v1", n := 3, k := 1, rank := 2, distanceClaim := 1, generatorCount := 2, hxCount := 0, hzCount := 2, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "823473e23aa3e1ba61e7d5d4973ad3b9c69ba03d2703db161c15f8cd2362ef44" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.repetition3_n_pos` with the stated hypotheses. -/
theorem repetition3_n_pos : 0 < repetition3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.repetition3_k_le_n` with the stated hypotheses. -/
theorem repetition3_k_le_n : repetition3Summary.k ≤ repetition3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.repetition3_distance_pos` with the stated hypotheses. -/
theorem repetition3_distance_pos : 0 < repetition3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.repetition3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem repetition3_rank_plus_k_le_n : repetition3Summary.rank + repetition3Summary.k ≤ repetition3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.repetition3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem repetition3_rank_plus_k_eq_n : repetition3Summary.rank + repetition3Summary.k = repetition3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.repetition3_generator_count_pos` with the stated hypotheses. -/
theorem repetition3_generator_count_pos : 0 < repetition3Summary.generatorCount := by decide

def rotated_surface_3Summary : CertificateSummary := { name := "rotated_surface_3", schema := "qec.certificate/v1", n := 9, k := 1, rank := 8, distanceClaim := 3, generatorCount := 8, hxCount := 4, hzCount := 4, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "ebc3eca5390e998c33ed6da7d8930761c2f1797eaf74318945ecfd11f4346ff0" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_3_n_pos` with the stated hypotheses. -/
theorem rotated_surface_3_n_pos : 0 < rotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_3_k_le_n` with the stated hypotheses. -/
theorem rotated_surface_3_k_le_n : rotated_surface_3Summary.k ≤ rotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_3_distance_pos` with the stated hypotheses. -/
theorem rotated_surface_3_distance_pos : 0 < rotated_surface_3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem rotated_surface_3_rank_plus_k_le_n : rotated_surface_3Summary.rank + rotated_surface_3Summary.k ≤ rotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem rotated_surface_3_rank_plus_k_eq_n : rotated_surface_3Summary.rank + rotated_surface_3Summary.k = rotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_3_generator_count_pos` with the stated hypotheses. -/
theorem rotated_surface_3_generator_count_pos : 0 < rotated_surface_3Summary.generatorCount := by decide

def rotated_surface_5Summary : CertificateSummary := { name := "rotated_surface_5", schema := "qec.certificate/v1", n := 25, k := 1, rank := 24, distanceClaim := 5, generatorCount := 24, hxCount := 12, hzCount := 12, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "f63e3a1d69971cad9d2e2e1e68ab36869f87d00aed8991212b9793604148e126" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_5_n_pos` with the stated hypotheses. -/
theorem rotated_surface_5_n_pos : 0 < rotated_surface_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_5_k_le_n` with the stated hypotheses. -/
theorem rotated_surface_5_k_le_n : rotated_surface_5Summary.k ≤ rotated_surface_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_5_distance_pos` with the stated hypotheses. -/
theorem rotated_surface_5_distance_pos : 0 < rotated_surface_5Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_5_rank_plus_k_le_n` with the stated hypotheses. -/
theorem rotated_surface_5_rank_plus_k_le_n : rotated_surface_5Summary.rank + rotated_surface_5Summary.k ≤ rotated_surface_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_5_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem rotated_surface_5_rank_plus_k_eq_n : rotated_surface_5Summary.rank + rotated_surface_5Summary.k = rotated_surface_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_5_generator_count_pos` with the stated hypotheses. -/
theorem rotated_surface_5_generator_count_pos : 0 < rotated_surface_5Summary.generatorCount := by decide

def rotated_surface_7Summary : CertificateSummary := { name := "rotated_surface_7", schema := "qec.certificate/v1", n := 49, k := 1, rank := 48, distanceClaim := 7, generatorCount := 48, hxCount := 24, hzCount := 24, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "2a68651d4355bdf3ddf1f1c5124843276b248b7bd2d2bbae0be8fb4ed7eaea87" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_7_n_pos` with the stated hypotheses. -/
theorem rotated_surface_7_n_pos : 0 < rotated_surface_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_7_k_le_n` with the stated hypotheses. -/
theorem rotated_surface_7_k_le_n : rotated_surface_7Summary.k ≤ rotated_surface_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_7_distance_pos` with the stated hypotheses. -/
theorem rotated_surface_7_distance_pos : 0 < rotated_surface_7Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_7_rank_plus_k_le_n` with the stated hypotheses. -/
theorem rotated_surface_7_rank_plus_k_le_n : rotated_surface_7Summary.rank + rotated_surface_7Summary.k ≤ rotated_surface_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_7_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem rotated_surface_7_rank_plus_k_eq_n : rotated_surface_7Summary.rank + rotated_surface_7Summary.k = rotated_surface_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.rotated_surface_7_generator_count_pos` with the stated hypotheses. -/
theorem rotated_surface_7_generator_count_pos : 0 < rotated_surface_7Summary.generatorCount := by decide

def steaneSummary : CertificateSummary := { name := "steane", schema := "qec.certificate/v1", n := 7, k := 1, rank := 6, distanceClaim := 3, generatorCount := 6, hxCount := 3, hzCount := 3, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "e9da02a6d1669743769cd41411962a3cd69c15271889a7117d83a64d185c65bb" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.steane_n_pos` with the stated hypotheses. -/
theorem steane_n_pos : 0 < steaneSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.steane_k_le_n` with the stated hypotheses. -/
theorem steane_k_le_n : steaneSummary.k ≤ steaneSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.steane_distance_pos` with the stated hypotheses. -/
theorem steane_distance_pos : 0 < steaneSummary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.steane_rank_plus_k_le_n` with the stated hypotheses. -/
theorem steane_rank_plus_k_le_n : steaneSummary.rank + steaneSummary.k ≤ steaneSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.steane_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem steane_rank_plus_k_eq_n : steaneSummary.rank + steaneSummary.k = steaneSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.steane_generator_count_pos` with the stated hypotheses. -/
theorem steane_generator_count_pos : 0 < steaneSummary.generatorCount := by decide

def tesseractSummary : CertificateSummary := { name := "tesseract", schema := "qec.subsystem_certificate/v1", n := 16, k := 4, rank := 10, distanceClaim := 4, generatorCount := 0, hxCount := 0, hzCount := 0, stabilizerCount := 10, gaugeCount := 4, logicalPairCount := 4, hasDecoder := true, sourceSha256 := "a476833b191d0b98bb9b051ba0d1b49a9c283f55fe02494eb17e94f6859b75c4" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.tesseract_n_pos` with the stated hypotheses. -/
theorem tesseract_n_pos : 0 < tesseractSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.tesseract_k_le_n` with the stated hypotheses. -/
theorem tesseract_k_le_n : tesseractSummary.k ≤ tesseractSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.tesseract_distance_pos` with the stated hypotheses. -/
theorem tesseract_distance_pos : 0 < tesseractSummary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.tesseract_rank_plus_k_le_n` with the stated hypotheses. -/
theorem tesseract_rank_plus_k_le_n : tesseractSummary.rank + tesseractSummary.k ≤ tesseractSummary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.tesseract_subsystem_counts` with the stated hypotheses. -/
theorem tesseract_subsystem_counts : tesseractSummary.stabilizerCount + tesseractSummary.gaugeCount = 14 := by decide

def toric3Summary : CertificateSummary := { name := "toric3", schema := "qec.certificate/v1", n := 18, k := 2, rank := 16, distanceClaim := 3, generatorCount := 18, hxCount := 9, hzCount := 9, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "50d51cd3dd94684236f07769c81abcd71597599562c81e2a4513a8312194e2f0" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric3_n_pos` with the stated hypotheses. -/
theorem toric3_n_pos : 0 < toric3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric3_k_le_n` with the stated hypotheses. -/
theorem toric3_k_le_n : toric3Summary.k ≤ toric3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric3_distance_pos` with the stated hypotheses. -/
theorem toric3_distance_pos : 0 < toric3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem toric3_rank_plus_k_le_n : toric3Summary.rank + toric3Summary.k ≤ toric3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem toric3_rank_plus_k_eq_n : toric3Summary.rank + toric3Summary.k = toric3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric3_generator_count_pos` with the stated hypotheses. -/
theorem toric3_generator_count_pos : 0 < toric3Summary.generatorCount := by decide

def toric5Summary : CertificateSummary := { name := "toric5", schema := "qec.certificate/v1", n := 50, k := 2, rank := 48, distanceClaim := 5, generatorCount := 50, hxCount := 25, hzCount := 25, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "5af2846d061f0cb3d061150edbf52ed0d18d5994639f9df1b926ca3696676eef" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric5_n_pos` with the stated hypotheses. -/
theorem toric5_n_pos : 0 < toric5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric5_k_le_n` with the stated hypotheses. -/
theorem toric5_k_le_n : toric5Summary.k ≤ toric5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric5_distance_pos` with the stated hypotheses. -/
theorem toric5_distance_pos : 0 < toric5Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric5_rank_plus_k_le_n` with the stated hypotheses. -/
theorem toric5_rank_plus_k_le_n : toric5Summary.rank + toric5Summary.k ≤ toric5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric5_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem toric5_rank_plus_k_eq_n : toric5Summary.rank + toric5Summary.k = toric5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric5_generator_count_pos` with the stated hypotheses. -/
theorem toric5_generator_count_pos : 0 < toric5Summary.generatorCount := by decide

def toric7Summary : CertificateSummary := { name := "toric7", schema := "qec.certificate/v1", n := 98, k := 2, rank := 96, distanceClaim := 7, generatorCount := 98, hxCount := 49, hzCount := 49, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 2, hasDecoder := true, sourceSha256 := "ea7d2538842b30662348f8fe325e3517db8c267b3b4493d0647fe5cb81cc9d82" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric7_n_pos` with the stated hypotheses. -/
theorem toric7_n_pos : 0 < toric7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric7_k_le_n` with the stated hypotheses. -/
theorem toric7_k_le_n : toric7Summary.k ≤ toric7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric7_distance_pos` with the stated hypotheses. -/
theorem toric7_distance_pos : 0 < toric7Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric7_rank_plus_k_le_n` with the stated hypotheses. -/
theorem toric7_rank_plus_k_le_n : toric7Summary.rank + toric7Summary.k ≤ toric7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric7_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem toric7_rank_plus_k_eq_n : toric7Summary.rank + toric7Summary.k = toric7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.toric7_generator_count_pos` with the stated hypotheses. -/
theorem toric7_generator_count_pos : 0 < toric7Summary.generatorCount := by decide

def triangular_color_3Summary : CertificateSummary := { name := "triangular_color_3", schema := "qec.certificate/v1", n := 7, k := 1, rank := 6, distanceClaim := 3, generatorCount := 6, hxCount := 3, hzCount := 3, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "0b743de6beb97c3f74eeea15522f6c38cccb095e4ceec9cbb9c84e5ddb865fe1" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_3_n_pos` with the stated hypotheses. -/
theorem triangular_color_3_n_pos : 0 < triangular_color_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_3_k_le_n` with the stated hypotheses. -/
theorem triangular_color_3_k_le_n : triangular_color_3Summary.k ≤ triangular_color_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_3_distance_pos` with the stated hypotheses. -/
theorem triangular_color_3_distance_pos : 0 < triangular_color_3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem triangular_color_3_rank_plus_k_le_n : triangular_color_3Summary.rank + triangular_color_3Summary.k ≤ triangular_color_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem triangular_color_3_rank_plus_k_eq_n : triangular_color_3Summary.rank + triangular_color_3Summary.k = triangular_color_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_3_generator_count_pos` with the stated hypotheses. -/
theorem triangular_color_3_generator_count_pos : 0 < triangular_color_3Summary.generatorCount := by decide

def triangular_color_5Summary : CertificateSummary := { name := "triangular_color_5", schema := "qec.certificate/v1", n := 19, k := 1, rank := 18, distanceClaim := 5, generatorCount := 18, hxCount := 9, hzCount := 9, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "4a15c0e03c6c8fcfab942cc735071b3794d6aebe166b6b78be56076fb00a4bdc" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_5_n_pos` with the stated hypotheses. -/
theorem triangular_color_5_n_pos : 0 < triangular_color_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_5_k_le_n` with the stated hypotheses. -/
theorem triangular_color_5_k_le_n : triangular_color_5Summary.k ≤ triangular_color_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_5_distance_pos` with the stated hypotheses. -/
theorem triangular_color_5_distance_pos : 0 < triangular_color_5Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_5_rank_plus_k_le_n` with the stated hypotheses. -/
theorem triangular_color_5_rank_plus_k_le_n : triangular_color_5Summary.rank + triangular_color_5Summary.k ≤ triangular_color_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_5_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem triangular_color_5_rank_plus_k_eq_n : triangular_color_5Summary.rank + triangular_color_5Summary.k = triangular_color_5Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_5_generator_count_pos` with the stated hypotheses. -/
theorem triangular_color_5_generator_count_pos : 0 < triangular_color_5Summary.generatorCount := by decide

def triangular_color_7Summary : CertificateSummary := { name := "triangular_color_7", schema := "qec.certificate/v1", n := 37, k := 1, rank := 36, distanceClaim := 7, generatorCount := 36, hxCount := 18, hzCount := 18, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "ecb9f8f2a022ef2ee40deaba99d20a1860947fb16704962d92ecf5dccbfb2f1d" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_7_n_pos` with the stated hypotheses. -/
theorem triangular_color_7_n_pos : 0 < triangular_color_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_7_k_le_n` with the stated hypotheses. -/
theorem triangular_color_7_k_le_n : triangular_color_7Summary.k ≤ triangular_color_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_7_distance_pos` with the stated hypotheses. -/
theorem triangular_color_7_distance_pos : 0 < triangular_color_7Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_7_rank_plus_k_le_n` with the stated hypotheses. -/
theorem triangular_color_7_rank_plus_k_le_n : triangular_color_7Summary.rank + triangular_color_7Summary.k ≤ triangular_color_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_7_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem triangular_color_7_rank_plus_k_eq_n : triangular_color_7Summary.rank + triangular_color_7Summary.k = triangular_color_7Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.triangular_color_7_generator_count_pos` with the stated hypotheses. -/
theorem triangular_color_7_generator_count_pos : 0 < triangular_color_7Summary.generatorCount := by decide

def unrotated_surface_3Summary : CertificateSummary := { name := "unrotated_surface_3", schema := "qec.certificate/v1", n := 13, k := 1, rank := 12, distanceClaim := 3, generatorCount := 12, hxCount := 6, hzCount := 6, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "26176a564e337413a6fc58ff1e22b9f77a857970888d96c34f49724dcd08d5c4" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.unrotated_surface_3_n_pos` with the stated hypotheses. -/
theorem unrotated_surface_3_n_pos : 0 < unrotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.unrotated_surface_3_k_le_n` with the stated hypotheses. -/
theorem unrotated_surface_3_k_le_n : unrotated_surface_3Summary.k ≤ unrotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.unrotated_surface_3_distance_pos` with the stated hypotheses. -/
theorem unrotated_surface_3_distance_pos : 0 < unrotated_surface_3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.unrotated_surface_3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem unrotated_surface_3_rank_plus_k_le_n : unrotated_surface_3Summary.rank + unrotated_surface_3Summary.k ≤ unrotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.unrotated_surface_3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem unrotated_surface_3_rank_plus_k_eq_n : unrotated_surface_3Summary.rank + unrotated_surface_3Summary.k = unrotated_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.unrotated_surface_3_generator_count_pos` with the stated hypotheses. -/
theorem unrotated_surface_3_generator_count_pos : 0 < unrotated_surface_3Summary.generatorCount := by decide

def zxxz_surface_3Summary : CertificateSummary := { name := "zxxz_surface_3", schema := "qec.certificate/v1", n := 9, k := 1, rank := 8, distanceClaim := 3, generatorCount := 8, hxCount := 0, hzCount := 0, stabilizerCount := 0, gaugeCount := 0, logicalPairCount := 1, hasDecoder := true, sourceSha256 := "9bf2b753d3948e7a6048fd36cf080e4b2393850ad060d9f69ca7edd8203e5dae" }
/-- Source contract for `QecReproduction.GeneratedFromCertificates.zxxz_surface_3_n_pos` with the stated hypotheses. -/
theorem zxxz_surface_3_n_pos : 0 < zxxz_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.zxxz_surface_3_k_le_n` with the stated hypotheses. -/
theorem zxxz_surface_3_k_le_n : zxxz_surface_3Summary.k ≤ zxxz_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.zxxz_surface_3_distance_pos` with the stated hypotheses. -/
theorem zxxz_surface_3_distance_pos : 0 < zxxz_surface_3Summary.distanceClaim := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.zxxz_surface_3_rank_plus_k_le_n` with the stated hypotheses. -/
theorem zxxz_surface_3_rank_plus_k_le_n : zxxz_surface_3Summary.rank + zxxz_surface_3Summary.k ≤ zxxz_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.zxxz_surface_3_rank_plus_k_eq_n` with the stated hypotheses. -/
theorem zxxz_surface_3_rank_plus_k_eq_n : zxxz_surface_3Summary.rank + zxxz_surface_3Summary.k = zxxz_surface_3Summary.n := by decide
/-- Source contract for `QecReproduction.GeneratedFromCertificates.zxxz_surface_3_generator_count_pos` with the stated hypotheses. -/
theorem zxxz_surface_3_generator_count_pos : 0 < zxxz_surface_3Summary.generatorCount := by decide

end QecReproduction.GeneratedFromCertificates
